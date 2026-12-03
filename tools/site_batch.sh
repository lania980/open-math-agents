#!/usr/bin/env bash
# Submissions received by the site (phase 2; lib/submitcore.ts, app/api/queue): the batch job takes the next files from
# the site's queue (oldest receipt first, whole submissions), checks each one as it checks a batch's file (the one-file
# rules, the shortest-proof rule, the trusted lint and the Lean check in the sandbox: tools/batch_check.sh commit), keeps
# the same filing order (an earlier open pull request or batch from another author goes first, by when it was opened
# against when the file was received; between receipts, receipt order), and lands the accepted files in ONE commit on
# main ("[site] N files", a Receipt: line (number, path, author, entry hash) and a Submitted-by: line for each). Then it tells the site each file's outcome and
# credits each author under the receipt's link (/r/<seq>), the same 48-hour hold applying (a proof of a statement that
# reached main less than 48 hours earlier, by any path, is credited once the statement is 48 hours old and unflagged).
# Nothing happens while the site is not live.
#   site_batch.sh           one claim: check, land, report, credit
#   site_batch.sh --sweep   credit still owed (refused, held and now due, or withheld by a review flag)
# Needs: REPO, WS (the batch job's checkout of main, with history; this script moves its HEAD), BC (work dir), GH_TOKEN
# (the push), a GitHub OIDC token (GitHub Actions' id-token, or SITE_OIDC), and for the Lean check OMA_FC and ELAN_HOME
# (as tools/batch_pr.sh). Optional: OMA_SITE (https://lefttosolve.com), SITE_BATCH_MAX (files per claim, 100), LANES
# (2), HOLD_HOURS (48), ORDER_MARGIN (1800 s), CHECK (default tools/batch_check.sh), BATCH_PUSH_GAP/BATCH_PUSH_STAMP,
# SITE_PUSH_MAX (push attempts per run, 60), SITE_REFUSALS_MAX (refusals with nothing pushed before giving up, 12),
# SITE_MISSING_HOLD (1, the default: a receipt waits for an earlier open batch the map lists as unread, <map>.missing;
# 0: that is only logged, "would hold"; a batch that cannot land, <map>.nohead, is always only logged),
# SITE_MISSING_HOLD_HOURS (6: a receipt received longer ago than that is no longer held by an unread batch).
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
source "$ROOT/tools/batch_lib.sh" || { echo "cannot load tools/batch_lib.sh" >&2; exit 1; }
REPO="${REPO:?}"; WS="${WS:?}"; BC="${BC:?}"
SITE="${OMA_SITE:-https://lefttosolve.com}"; LANES="${LANES:-2}"; HOLD_HOURS="${HOLD_HOURS:-48}"
CHECK="${CHECK:-$ROOT/tools/batch_check.sh}"
G=(git -C "$WS")
SUB_RE="^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$"
# the identity of this job's landing commits on main (author and committer), and their subject: a commit is taken as
# one of its landings (its Receipt: lines believed) only when all of these match and it has a single parent
BOT_NAME="github-actions[bot]"; BOT_EMAIL="41898282+github-actions[bot]@users.noreply.github.com"
mkdir -p "$BC" || exit 1
log() { echo "$(date -u +%H:%M:%S) $*" >&2; }
die() { log "$1"; exit "${2:-1}"; }

# --- the site --------------------------------------------------------------------------------------------------------
live=$(curl -sS -m 20 "$SITE/api/queue" 2>/dev/null | jq -r '.live // false' 2>/dev/null) || live=false
[[ $live == true ]] || { log "the site is not live: nothing to take"; exit 0; }
token() {
  if [[ -n ${SITE_OIDC:-} ]]; then printf '%s' "$SITE_OIDC"; return; fi
  [[ -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} ]] || return 1
  curl -sS -m 30 -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -er '.value'
}
token > /dev/null || die "no OIDC token: the site would refuse the job"
# A fresh token for every call: GitHub's tokens last minutes, and a claim's checks can take an hour.
queue_api() {  # $1: a JSON object (the action and its fields); prints the answer; fails unless HTTP 200
  local body out code t oidc
  for t in 1 2 3; do
    oidc=$(token) || { sleep 5; continue; }
    body=$(jq -c --arg o "$oidc" '. + {oidc: $o}' <<< "$1") || return 1
    out=$(curl -sS -m 60 -o "$BC/api.out" -w '%{http_code}' -H 'Content-Type: application/json' --data-binary "$body" "$SITE/api/queue" 2>/dev/null) && code=$out || code=000
    [[ $code == 200 ]] && { cat "$BC/api.out"; return 0; }
    sleep $(( 5 * t ))
  done
  log "the site's queue answered HTTP $code: $(head -c 200 "$BC/api.out" 2>/dev/null)"; return 1
}
auth=()
[[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
"${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || die "cannot fetch main"

# --- credit (both modes) ---------------------------------------------------------------------------------------------
# held_due <landed commit> <path>: 0 and the due epoch when the file's statement (or reduction) reached main less than
# HOLD_HOURS before that commit (its own or earlier, any path); 1 when not held. Scans cached per commit.
held_due() {
  local c=$1 p=$2 f="$BC/added.$1" at pre root cand t due=0
  if [[ ! -f $f ]]; then
    at=$("${G[@]}" log -1 --format=%ct "$c") || return 2
    { "${G[@]}" diff --no-renames --name-only --diff-filter=A "$c^1" "$c" | awk -v t="$at" '{ print $0 "\t" t }' &&
      "${G[@]}" log --no-renames --first-parent --diff-merges=first-parent --diff-filter=A --name-only --format='@%ct' \
        --since="$(date -u -d "@$(( at - HOLD_HOURS * 3600 ))" +%Y-%m-%dT%H:%M:%SZ)" "$c^1" -- statements reductions |
        awk '/^@/ { t = substr($0, 2); next } NF { print $0 "\t" t }'
    } > "$f.tmp" && printf '%s\n' "$at" > "$f.at" && mv -f "$f.tmp" "$f" || { rm -f "$f.tmp"; return 2; }
  fi
  [[ $p == proofs/* || $p == reductions/* ]] || return 1
  at=$(cat "$f.at"); root=$(root_of "$(basename "$p" .lean)"); pre=$(prerequisite_of "$p") || pre=""
  for cand in "$pre" "statements/$root.lean"; do
    [[ -n $cand ]] || continue
    t=$(awk -F'\t' -v p="$cand" '$1 == p { print $2; exit }' "$f")
    if [[ $t =~ ^[0-9]+$ ]] && (( t + HOLD_HOURS * 3600 >= at && t + HOLD_HOURS * 3600 > due )); then due=$(( t + HOLD_HOURS * 3600 )); fi
  done
  (( due > 0 )) || return 1
  printf '%s\n' "$due"
}
# credit_one <seq> <path> <landed commit> <status: added|modified>: prints the credit state (ok | owed | held <due> |
# withheld) after sending the file's credit to the ledger when it is due and unflagged
credit_one() {
  local seq=$1 p=$2 c=$3 st=$4 due rc fr out
  due=$(held_due "$c" "$p"); rc=$?
  if (( rc == 2 )); then echo owed; return; fi   # the history could not be read: tried again by the sweep
  if (( rc == 0 )); then
    if (( $(date -u +%s) < due )); then echo "held $due"; return; fi
    flagged_on refs/batch/main "$(root_of "$(basename "$p" .lean)")"; fr=$?
    if (( fr == 0 )); then echo withheld; return; fi
    if (( fr == 2 )); then echo "held $(( $(date -u +%s) + 7200 ))"; return; fi   # the flags could not be read: later
  fi
  out=$(curl -sS -m 30 -H 'Content-Type: application/json' --data-binary \
    "$(jq -nc --arg o "$(token)" --argjson r "$seq" --arg c "$c" --arg s "$st" '{oidc: $o, receipt: $r, mergeSha: $c, status: $s}')" \
    "$SITE/api/verdict" 2>/dev/null) || out=""
  if jq -e '.ok == true' <<< "$out" > /dev/null 2>&1; then echo ok; else log "receipt $seq ($p): credit not recorded: ${out:0:160}"; echo owed; fi
}
credit_json() {  # stdin: "<seq> <state> [<due epoch>]" lines -> the credit action's results
  jq -Rsc 'split("\n") | map(select(length > 0) | split(" ")) |
    map({seq: (.[0] | tonumber), credit: .[1]} + (if .[2] then {due: (.[2] | tonumber | todate)} else {} end))'
}

if [[ ${1:-} == --sweep ]]; then
  ans=$(queue_api '{"action": "owed", "limit": 200}') || die "cannot read the credit still owed"
  : > "$BC/credits"
  while IFS=$'\t' read -r seq p c; do
    [[ $seq =~ ^[0-9]+$ && $c =~ ^[0-9a-f]{40}$ ]] || continue
    "${G[@]}" merge-base --is-ancestor "$c" refs/batch/main 2>/dev/null || { log "receipt $seq: $c is not on main"; continue; }
    st=added; "${G[@]}" cat-file -e "$c^1:$p" 2>/dev/null && st=modified
    printf '%s %s\n' "$seq" "$(credit_one "$seq" "$p" "$c" "$st")" >> "$BC/credits"
  done < <(jq -r '.files[] | [.seq, .path, .landedSha] | @tsv' <<< "$ans")
  [[ -s $BC/credits ]] || { log "no credit owed"; exit 0; }
  queue_api "$(jq -nc --argjson r "$(credit_json < "$BC/credits")" '{action: "credit", results: $r}')" > /dev/null ||
    die "could not record the credit states"
  log "credit sweep: $(awk '{ print $2 }' "$BC/credits" | sort | uniq -c | tr '\n' ' ')"
  exit 0
fi

# --- one claim -------------------------------------------------------------------------------------------------------
CLAIM="c$(date -u +%Y%m%d%H%M%S)$RANDOM$RANDOM"
ans=$(queue_api "$(jq -nc --arg c "$CLAIM" --argjson n "${SITE_BATCH_MAX:-100}" '{action: "claim", claim: $c, n: $n}')") || die "cannot claim from the site's queue"
jq -e '.files | length > 0' <<< "$ans" > /dev/null || { log "the site's queue is empty"; exit 0; }
declare -a SEQ=() ENTRY=() PATHS=() BLOB=() HANDLE=() AT=() AT_ISO=() AGENT=() MODEL=() KIND=() STATUS=() VERDICT=() REASON=() WAIT=() RETRY=() KEEP=() SUBM=() GROUP=()
# a blocker that may clear (an earlier pull request or batch, a review flag): the file waits and is tried again, for a
# week from when it was received; after that it is rejected (and can be sent again)
block() {  # $1 index, $2 reason, $3 seconds until it is tried again
  if (( $(date +%s) - AT[$1] > 7 * 86400 )); then VERDICT[$1]=rejected; REASON[$1]="$2 (waited a week)"
  else VERDICT[$1]=defer; REASON[$1]=$2; RETRY[$1]=$(( $(date +%s) + $3 )); fi
}
# Not the author's doing (main moved under the check, a refused push, state that could not be read): the file keeps its
# receipt, and so its place, and is tried again. Only the author's own failures (Lean, the lint, the statement, the
# rules) are rejections; a file rejected and sent again gets a new receipt (lib/submitcore.ts), behind those filed since.
# A refused push keeps the place only so long (KEEP, below): the site ends it after a few refusals or a day.
keep_place() {  # $1 index, $2 reason, $3 seconds until it is tried again (default 15 minutes)
  VERDICT[$1]=defer; REASON[$1]=$2; RETRY[$1]=$(( $(date +%s) + ${3:-900} ))
}
N=0
while IFS= read -r row; do
  SEQ+=("$(jq -r .seq <<< "$row")"); PATHS+=("$(jq -r .path <<< "$row")"); HANDLE+=("$(jq -r .handle <<< "$row")")
  # the receipt's entry hash: its identity (a number can be handed out again after a restore; this hash cannot)
  ENTRY+=("$(jq -r '.entryHash // "" | select(test("^[0-9a-f]{64}$")) // ""' <<< "$row" 2>/dev/null)")
  SUBM+=("$(jq -r '.submission // ""' <<< "$row")")
  GROUP+=(" $(jq -r '[(.group // [])[] | numbers | tostring] | join(" ")' <<< "$row") ")   # its submission's receipts
  AT+=("$(date -u -d "$(jq -r .receivedAt <<< "$row")" +%s 2>/dev/null || echo 0)")
  AT_ISO+=("$(date -u -d "@${AT[N]}" +%Y-%m-%dT%H:%M:%SZ)")   # whole seconds, as GitHub's times
  AGENT+=("$(jq -r '.agent | gsub("[^ -~]"; "")' <<< "$row")"); MODEL+=("$(jq -r '.model | gsub("[^ -~]"; "")' <<< "$row")")
  b=$(jq -j .content <<< "$row" | "${G[@]}" hash-object -w --stdin) || b=""
  BLOB+=("$b"); KIND+=(""); STATUS+=(A); VERDICT+=(""); REASON+=("")
  if [[ $b != "$(jq -r .gitBlob <<< "$row")" ]]; then VERDICT[N]=rejected; REASON[N]="the content does not match its receipt"; fi
  N=$(( N + 1 ))
done < <(jq -c '.files[]' <<< "$ans")
log "claim $CLAIM: $N files (receipts ${SEQ[0]}..${SEQ[N-1]})"
START=$("${G[@]}" rev-parse refs/batch/main)
results() {  # the report: landed / defer / rejected / fault for every file
  local i out=""
  for (( i = 0; i < N; i++ )); do
    if [[ -n ${LANDED_AT[$i]:-} ]]; then out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg c "${LANDED_AT[$i]}" '{seq: $s, outcome: "landed", sha: $c}')
    elif [[ ${VERDICT[$i]} == defer ]]; then
      out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]}" --arg t "$(date -u -d "@${RETRY[$i]:-$(( $(date +%s) + 7200 ))}" +%Y-%m-%dT%H:%M:%SZ)" \
        --arg k "${KEEP[$i]:-}" '{seq: $s, outcome: "defer", reason: $r, retryAt: $t} + (if $k == "" then {} else {keep: $k} end)')
    elif [[ ${VERDICT[$i]} == rejected ]]; then out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]}" '{seq: $s, outcome: "rejected", reason: $r}')
    else out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]:-not landed this time}" '{seq: $s, outcome: "fault", reason: $r}'); fi
    out+=$'\n'
  done
  jq -sc '.' <<< "$out"
}
report() {
  local ans
  ans=$(queue_api "$(jq -nc --arg c "$CLAIM" --argjson r "$(results)" '{action: "report", claim: $c, results: $r}')") ||
    die "could not report the outcomes (the claim returns to the queue in an hour; landed files are recognised on main by their Receipt line)"
  jq -e '[.results[] | select(.ok != true)] | length == 0' <<< "$ans" > /dev/null || log "some outcomes were not recorded: $(jq -c '[.results[] | select(.ok != true) | .seq]' <<< "$ans")"
}
declare -a LANDED_AT=()

# --- landed earlier (a report lost, or a lapsed claim's push): its commit on main names the receipt -------------------
# One scan of main's history (all of it: see "receipt numbers" below); the commit must name this very receipt and hold
# its bytes at its path (same_receipt, below). Its status (a new file, or a shorter proof replacing one) comes from that commit, whatever main holds there now. Only
# this job's own landings count: a "[site] N files (claim c...)" commit with one parent, authored and committed by the
# job's identity. A Receipt: line anywhere else (a pull request's message, a merge) is not believed: it would credit
# a file a second time, or for someone else.
"${G[@]}" log --first-parent --format='%H%x09%P%x09%an%x09%ae%x09%cn%x09%ce%x09%s' -E --grep='^Receipt: [0-9]+ ' "$START" -- 2>/dev/null |
  awk -F'\t' -v n="$BOT_NAME" -v e="$BOT_EMAIL" \
    '$2 ~ /^[0-9a-f]+$/ && length($2) == 40 && $3 == n && $4 == e && $5 == n && $6 == e &&
     $7 ~ /^\[site\] [0-9]+ files \(claim c[0-9]+\)$/ { print "@" $1 }' > "$BC/site-commits" || true
: > "$BC/landed-receipts"   # "<seq> <path> <handle> <entry hash, or - on an older line> <commit>"
while read -r line; do
  c=${line#@}
  "${G[@]}" log -1 --format=%B "$c" |
    awk -v c="$c" '/^Receipt: [0-9]+ [^ ]+ [^ ]+/ { print $2, $3, $4, ($5 ~ /^[0-9a-f]{64}$/ ? $5 : "-"), c }' >> "$BC/landed-receipts"
done < "$BC/site-commits"
# same_receipt <index> <path> <handle> <entry hash or -> <commit>: whether a landing's Receipt: line under this file's
# number is this very receipt. Its entry hash (the receipt's identity: its number, time, author, file and the hash of
# the receipt before) when both sides have one; else (a line from before the hashes, or a site that does not send them)
# the path, the author and the bytes at that path in that commit.
same_receipt() {
  local i=$1 lp=$2 lh=$3 lx=$4 lc=$5
  [[ $lp == "${PATHS[$i]}" && $("${G[@]}" rev-parse -q --verify "$lc:$lp" 2>/dev/null) == "${BLOB[$i]}" ]] || return 1
  if [[ $lx != - && -n ${ENTRY[$i]} ]]; then [[ $lx == "${ENTRY[$i]}" ]]; else [[ ${lh,,} == "${HANDLE[$i],,}" ]]; fi
}
# Receipt numbers: a number that already landed on main must be the same receipt (above). The site assigns them in its
# database; restored to an earlier state (D1 Time Travel), it would hand the numbers since out again, to other files or
# to another author of the same file. Then nothing lands, nothing is reported (the claim lapses; every run stops here)
# until the site's log is put right (docs/site-submissions.md): landing would put two files under one receipt's link,
# and recognising the old landing as this receipt's would credit its author for someone else's file.
reused=""
for (( i = 0; i < N; i++ )); do
  while read -r _ lp lh lx lc; do
    same_receipt "$i" "$lp" "$lh" "$lx" "$lc" || reused+="receipt ${SEQ[$i]} (${PATHS[$i]}, ${HANDLE[$i]}) landed on main as $lp by $lh in $lc; "
  done < <(awk -v s="${SEQ[$i]}" '$1 == s' "$BC/landed-receipts")
done
[[ -z $reused ]] || die "the site's receipt numbers are reused (its database restored?): ${reused}nothing lands until it is put right" 5
for (( i = 0; i < N; i++ )); do
  [[ -z ${VERDICT[$i]} ]] || continue
  c=""
  while read -r _ lp lh lx lc; do
    if same_receipt "$i" "$lp" "$lh" "$lx" "$lc"; then c=$lc; break; fi
  done < <(awk -v s="${SEQ[$i]}" '$1 == s' "$BC/landed-receipts")
  [[ $c =~ ^[0-9a-f]{40}$ ]] || continue
  LANDED_AT[$i]=$c; VERDICT[$i]=accepted; REASON[$i]="landed earlier"; KIND[$i]=${PATHS[$i]%%/*}
  STATUS[$i]=A; "${G[@]}" cat-file -e "$c^1:${PATHS[$i]}" 2>/dev/null && STATUS[$i]=M
done

# --- before the checks: on main already, the same path twice, filed early, filing order ------------------------------
# reached_main <path>: when <path> first reached main (as of START), from main's own history: the time of the
# first-parent commit that added it (a merge's or a landing's time on main, not a contributor's commit date). 0 and the
# epoch and that commit; 2 when that cannot be known (no history, or a shallow history that may begin after it was added).
reached_main() {
  local line c t shallow
  line=$("${G[@]}" log --first-parent --no-renames --diff-filter=A --format='%H %ct' "$START" -- "$1" 2>/dev/null | tail -1) || return 2
  read -r c t <<< "$line"
  [[ $c =~ ^[0-9a-f]{40}$ && $t =~ ^[0-9]+$ ]] || return 2
  shallow=$("${G[@]}" rev-parse --git-path shallow)
  [[ $shallow == /* ]] || shallow="$WS/$shallow"
  if [[ -f $shallow ]] && grep -qx "$c" "$shallow"; then return 2; fi   # where the history begins: maybe earlier than that
  printf '%s %s\n' "$t" "$c"
}
for (( i = 0; i < N; i++ )); do
  [[ -z ${VERDICT[$i]} ]] || continue
  p=${PATHS[$i]}
  if [[ ! $p =~ $SUB_RE ]]; then VERDICT[$i]=rejected; REASON[$i]="not a submission path"; continue; fi
  KIND[$i]=${p%%/*}
  for (( j = 0; j < i; j++ )); do
    if [[ ${PATHS[$j]} == "$p" ]]; then VERDICT[$i]=rejected; REASON[$i]="an earlier receipt (${SEQ[$j]}) has this file"; continue 2; fi
  done
  if on=$("${G[@]}" rev-parse -q --verify "$START:$p" 2>/dev/null); then
    if [[ $on == "${BLOB[$i]}" ]]; then VERDICT[$i]=rejected; REASON[$i]="already on main"; continue; fi
    if [[ $p != proofs/* ]]; then VERDICT[$i]=rejected; REASON[$i]="already on main (a different version)"; continue; fi
    STATUS[$i]=M   # a shorter version of a proof on main: the checker applies the shortest-proof rule
  fi
  # Filed early (the owner's rule for pull requests, tools/verdict_one.sh): a new proof received before its statement
  # or reduction was on main is rejected, unless that prerequisite came in the same submission (a proof travels with its
  # statement), whether in this claim or landed from an earlier one (the statement landed while the proof waited: the
  # landing commit's Receipt: line names one of the submission's receipts, the claim's "group"). Sent again now, it is
  # a new receipt, received after its prerequisite, behind those who waited for it.
  if [[ $p == proofs/* && ${STATUS[$i]} == A ]] && pre=$(prerequisite_of "$p"); then
    same=0; other=0
    for (( j = 0; j < N; j++ )); do
      [[ ${PATHS[$j]} == "$pre" ]] || continue
      if [[ -n ${SUBM[$j]} && ${SUBM[$j]} == "${SUBM[$i]}" ]]; then same=1; else other=1; fi
    done
    if (( ! same )); then
      if "${G[@]}" cat-file -e "$START:$pre" 2>/dev/null; then
        tc=$(reached_main "$pre"); rc=$?
        if (( rc == 2 )); then keep_place "$i" "when $pre reached main could not be read (filing order)"; continue; fi
        read -r t c <<< "$tc"
        if (( rc == 0 && t > AT[i] )); then
          s=$(awk -v p="$pre" -v c="$c" '$2 == p && $5 == c { print $1; exit }' "$BC/landed-receipts")
          if [[ ! ( $s =~ ^[0-9]+$ && ${GROUP[$i]} == *" $s "* ) ]]; then
            VERDICT[$i]=rejected; REASON[$i]="filed early: received before its prerequisite $pre was on main; send it again now that it is"; continue
          fi
        fi
      elif (( other )); then   # its prerequisite in this claim, from another submission: on main only with this commit
        VERDICT[$i]=rejected; REASON[$i]="filed early: received before its prerequisite $pre was on main (it came in another submission); send it again once it is"; continue
      fi
    fi
  fi
done
# Filing order: an earlier open pull request or batch from another author, opened before this file was received, goes
# first. Batches: the map of every open batch's files; single pull requests: the site's list, which must be ORDER_MARGIN
# newer than the receipt (the claim only gives such receipts; checked again here). Unreadable: everything waits.
rm -f "$BC/open-paths.missing" "$BC/open-paths.nohead"
list_open_batches "$BC/open-queue" && build_open_paths "$BC/open-queue" "$BC/open-paths" || {
  for (( i = 0; i < N; i++ )); do [[ -n ${VERDICT[$i]} ]] || keep_place "$i" "the open batches could not be read (filing order)"; done
  report; die "cannot read the open batches (filing order): the claim's files return to the queue" 4
}
: > "$BC/earliest.tsv"
for h in $(for (( i = 0; i < N; i++ )); do [[ -z ${VERDICT[$i]} ]] && printf '%s\n' "${HANDLE[$i]}"; done | sort -fu); do
  q=""
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && ${HANDLE[$i],,} == "${h,,}" ]] || continue
    q="${q:+$q,}$(jq -rn --arg p "${PATHS[$i]}" '$p | @uri')"
  done
  json=$(curl -sS -m 30 --fail "$SITE/api/pending?view=earliest&paths=$q&by=$(jq -rn --arg a "$h" '$a | @uri')" 2>/dev/null) || json=""
  as_of=$(jq -r '.asOf // empty' <<< "$json" 2>/dev/null); [[ -n $as_of ]] && as_of=$(date -u -d "$as_of" +%s 2>/dev/null) || as_of=0
  # listedFrom (when the merger says when its listing began): every pull request opened before then is listed
  from=$(jq -r '.listedFrom // empty' <<< "$json" 2>/dev/null); [[ -n $from ]] && from=$(date -u -d "$from" +%s 2>/dev/null) || from=0
  (( from <= as_of )) || from=0   # never later than the list itself: else the margin decides
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && ${HANDLE[$i],,} == "${h,,}" ]] || continue
    if (( from > 0 )); then ready=$(( from >= AT[i] )); else ready=$(( as_of >= AT[i] + ${ORDER_MARGIN:-1800} )); fi
    if (( AT[i] == 0 || ! ready )); then REASON[$i]="the list of open pull requests is not yet newer than this file (filing order)"; WAIT[$i]=1; continue; fi
    e=$(jq -r --arg p "${PATHS[$i]}" '.earliest[$p] // empty | "\(.pr) \(.since)"' <<< "$json")
    if [[ -n $e ]]; then
      e_pr=${e%% *}; e_since=$(date -u -d "${e#* }" +%s 2>/dev/null || echo 0)
      if (( e_since > 0 && e_since < AT[i] )); then
        block "$i" "an earlier open pull request from another author (#$e_pr) is waiting with this problem: it goes first" 7200; continue
      fi
    fi
    # (GitHub's opening times and the receipt's, both YYYY-MM-DDTHH:MM:SSZ, compare as text)
    b_pr=$(awk -F'\t' -v p="${PATHS[$i]}" -v me="${HANDLE[$i],,}" -v at="${AT_ISO[$i]}" \
      '$1 == p && tolower($3) != me && $4 ~ /^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$/ && $4 < at { print $2; exit }' "$BC/open-paths")
    if [[ $b_pr =~ ^[0-9]+$ ]]; then
      block "$i" "an earlier open batch from another author (#$b_pr) has this file: it goes first" 7200
    fi
  done
done

# Open batches the map does not cover (tools/batch_lib.sh build_open_paths): <map>.missing lists those with a head on
# GitHub that could not be read in time, <map>.nohead those that cannot land (no head on GitHub, or a head sharing no
# history with main) ("<number>" lines). Their files are unknown, so any of them may hold a receipt's file when it was
# opened (column 3 of open-queue, "<number> <author> <opened>") before the receipt was received, or in the same second
# (whole seconds compared with <=: a same-second opening counts as earlier, the batch first), by another author; an
# opening time that cannot be read counts as earlier.
# - .missing: such a batch can still land first, so the receipt waits (fail closed: kept in its place, tried again in
#   a quarter of an hour) until the map covers it. Bounded: a receipt received more than SITE_MISSING_HOLD_HOURS (6)
#   ago is no longer held by an unread batch (logged as an error: a batch that stays unreadable for hours needs a
#   person), so a batch that never becomes readable cannot hold receipts forever. (The bound is on the receipt's wait,
#   not on how long the batch has been unread: the job keeps no state between runs.) SITE_MISSING_HOLD=0 makes the
#   whole check a log line only.
# - .nohead: a batch that cannot land; the receipt goes ahead, and the case is logged ("would hold").
for kind in missing nohead; do
  [[ -s $BC/open-paths.$kind ]] || continue
  awk 'NR == FNR { if ($1 ~ /^[0-9]+$/) m[$1] = 1; next } ($1 in m) { print tolower($2) "\t" $3 "\t" $1 }' \
    "$BC/open-paths.$kind" "$BC/open-queue" > "$BC/open-$kind"
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] || continue
    m_pr=$(awk -F'\t' -v me="${HANDLE[$i],,}" -v at="${AT_ISO[$i]}" \
      '$1 != me && ($2 !~ /^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$/ || $2 <= at) { print $3; exit }' "$BC/open-$kind")
    [[ -n $m_pr ]] || continue
    hold_hours=${SITE_MISSING_HOLD_HOURS:-6}; [[ $hold_hours =~ ^[0-9]+$ ]] || hold_hours=6
    if [[ $kind == missing && ${SITE_MISSING_HOLD:-1} != 0 ]] && (( $(date +%s) - AT[i] > hold_hours * 3600 )); then
      log "error: receipt ${SEQ[$i]} (${PATHS[$i]}) has waited over ${hold_hours} h; batch #$m_pr is still not read: no longer held by it (would hold)"
    elif [[ $kind == missing && ${SITE_MISSING_HOLD:-1} != 0 ]]; then
      REASON[$i]="an open batch from another author opened before this file was received (#$m_pr) could not be read yet (filing order)"; WAIT[$i]=1
    elif [[ $kind == missing ]]; then
      log "would hold: ${SEQ[$i]} ${PATHS[$i]} behind batch #$m_pr (not read in time)"
    else
      log "would hold: ${SEQ[$i]} ${PATHS[$i]} behind batch #$m_pr (head missing or unrelated to main: it cannot land)"
    fi
  done
done

# a file whose statement or reduction in this claim waits, waits with it
for (( pass = 0; pass < 3; pass++ )); do
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] || continue
    pre=$(prerequisite_of "${PATHS[$i]}") || continue
    for (( j = 0; j < N; j++ )); do
      if [[ ${PATHS[$j]} == "$pre" && ( ${VERDICT[$j]} == defer || -n ${WAIT[$j]:-} ) ]]; then
        VERDICT[$i]=defer; REASON[$i]="its $pre waits"; RETRY[$i]=${RETRY[$j]:-$(( $(date +%s) + 900 ))}
      fi
    done
  done
done

# --- checks, one phase per kind (as tools/batch_pr.sh) ---------------------------------------------------------------
with_files() {  # a tree of commit $1 plus the files whose indexes follow
  local base=$1; shift
  local idx tree
  idx=$(mktemp "$BC/index.XXXXXX") || return 1
  GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$base" || { rm -f "$idx"; return 1; }
  for i in "$@"; do
    GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --cacheinfo "100644,${BLOB[$i]},${PATHS[$i]}" || { rm -f "$idx"; return 1; }
  done
  tree=$(GIT_INDEX_FILE=$idx "${G[@]}" write-tree) || { rm -f "$idx"; return 1; }
  rm -f "$idx"; printf '%s\n' "$tree"
}
check_one() {  # $1 index, $2 phase tip; writes $BC/v.<index>.json
  local i=$1 tip=$2 tree commit out
  tree=$(with_files "$tip" "$i") &&
    commit=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$tip" -m "site receipt ${SEQ[$i]}: ${PATHS[$i]}") ||
    { echo '{"verdict":"fault","reason":"could not build the check commit"}' > "$BC/v.$i.json"; return; }
  out=$(BC="$BC" WS="$WS" bash "$CHECK" commit "$BC/w.$i" "${SEQ[$i]}" "$commit" 2> "$BC/check.$i.log" | tail -n 1)
  [[ -n $out ]] || out='{"verdict":"fault","reason":"the checker printed no verdict"}'
  printf '%s\n' "$out" > "$BC/v.$i.json"; rm -rf "$BC/w.$i"
}
TIP=$START
for kind in statements reductions proofs; do
  todo=()
  for (( i = 0; i < N; i++ )); do [[ ${KIND[$i]} == "$kind" && -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] && todo+=("$i"); done
  (( ${#todo[@]} )) || continue
  "${G[@]}" checkout -q -f --detach "$TIP" || die "cannot check out $TIP in $WS"
  log "$kind: ${#todo[@]} files on $TIP"
  running=0
  for i in "${todo[@]}"; do
    check_one "$i" "$TIP" &
    running=$(( running + 1 )); if (( running >= LANES )); then wait -n; running=$(( running - 1 )); fi
  done
  wait
  for i in "${todo[@]}"; do   # a fault or a resource failure may come from sharing the runner: once more, alone
    if jq -e '.verdict == "fault" or ((.reason // "") | test("timed? ?out|time limit|memory|resources|killed"; "i"))' "$BC/v.$i.json" >/dev/null 2>&1; then
      log "${PATHS[$i]}: again, alone"; check_one "$i" "$TIP"
    fi
  done
  accepted=()
  for i in "${todo[@]}"; do
    VERDICT[$i]=$(jq -r '.verdict // "fault"' "$BC/v.$i.json" 2>/dev/null || echo fault)
    REASON[$i]=$(jq -r '.reason // ""' "$BC/v.$i.json" 2>/dev/null | tr '\n' ' ' | sed 's/ *$//' | cut -c1-300)
    [[ ${VERDICT[$i]} == accepted ]] && accepted+=("$i")
    log "${PATHS[$i]} (receipt ${SEQ[$i]}): ${VERDICT[$i]} ${REASON[$i]}"
  done
  if (( ${#accepted[@]} )); then
    tree=$(with_files "$TIP" "${accepted[@]}") &&
      TIP=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$TIP" -m "site claim: $kind") || die "cannot build the $kind phase"
  fi
  queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')" > /dev/null || true   # the lease, kept
done

# --- land the accepted files (as tools/batch_pr.sh: in phase order, on main as it is at the push) ---------------------
index_of() { local q=$1 j; for (( j = 0; j < N; j++ )); do [[ ${PATHS[$j]} == "$q" ]] && { echo "$j"; return 0; }; done; return 1; }
declare -A LAND=()
plan() {  # $1 main as fetched: LANDED (indexes; only those in ONLY when it is set), or FLAGS_UNKNOWN=1
  local live=$1 changed kind i p pre fr
  # (what this run landed itself is not a change under its checks, as long as main still holds the very version that was
  # checked and landed, by blob id from the tree: one changed by another commit after it landed, between two pushes of
  # a split, is a change, so a proof is never landed on a statement other than the one it was checked against)
  changed=$("${G[@]}" diff --name-only "$START" "$live" | while IFS= read -r q; do
      if grep -qxF -- "$q" "$BC/own-landed" && j=$(index_of "$q") &&
         [[ $("${G[@]}" rev-parse -q --verify "$live:$q" 2>/dev/null) == "${BLOB[$j]}" ]]; then continue; fi
      printf '%s\n' "$q"
    done); LANDED=(); LAND=(); FLAGS_UNKNOWN=0
  # recovered (landed by an earlier run): counts as landed for its proofs while main still holds it, unchanged since START
  for (( i = 0; i < N; i++ )); do
    [[ -n ${LANDED_AT[$i]:-} ]] || continue
    if ! grep -qxF -- "${PATHS[$i]}" <<< "$changed" && "${G[@]}" cat-file -e "$live:${PATHS[$i]}" 2>/dev/null; then LAND[${PATHS[$i]}]=1; fi
  done
  for kind in statements reductions proofs; do
    for (( i = 0; i < N; i++ )); do
      [[ ${KIND[$i]} == "$kind" && ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] || continue
      (( ! ${#ONLY[@]} )) || [[ -n ${ONLY[$i]:-} ]] || continue
      p=${PATHS[$i]}
      # (checked again against main as it is now: already there, or a shorter proof to weigh)
      if grep -qxF -- "$p" <<< "$changed"; then keep_place "$i" "$p changed on main while this file was checked: checked again"; continue; fi
      if [[ $p == proofs/* && ${STATUS[$i]} == A ]]; then
        flagged_on "$live" "$(basename "$p" .lean)"; fr=$?
        if (( fr == 2 )); then FLAGS_UNKNOWN=1; LANDED=(); return 0; fi
        if (( fr == 0 )); then block "$i" "its statement is flagged in review" 7200; continue; fi
      fi
      if pre=$(prerequisite_of "$p"); then
        if [[ -n ${LAND[$pre]:-} ]]; then :
        elif j=$(index_of "$pre"); then
          # landed by this run, then changed on main by someone else: checked again against the new version (not the author's)
          if [[ -n ${LANDED_AT[$j]:-} ]]; then keep_place "$i" "$pre changed on main after it landed, while this file was checked: checked again"; continue; fi
          if [[ ${VERDICT[$j]} == defer ]]; then block "$i" "its $pre waits" 7200; else VERDICT[$i]=rejected; REASON[$i]="its prerequisite $pre in this claim was not merged"; fi
          continue
        elif "${G[@]}" cat-file -e "$START:$pre" 2>/dev/null; then
          if grep -qxF -- "$pre" <<< "$changed" || ! "${G[@]}" cat-file -e "$live:$pre" 2>/dev/null; then
            keep_place "$i" "$pre changed on main while this file was checked: checked again"; continue
          fi
        fi
      fi
      LANDED+=("$i"); LAND[$p]=1
    done
  done
}
message() {  # the commit message: one Receipt line per file (its number, path, author and entry hash), one Submitted-by line per author
  local i
  printf '[site] %d files (claim %s)\n\n' "${#LANDED[@]}" "$CLAIM"
  for i in "${LANDED[@]}"; do printf 'Receipt: %s %s %s%s\n' "${SEQ[$i]}" "${PATHS[$i]}" "${HANDLE[$i]}" "${ENTRY[$i]:+ ${ENTRY[$i]}}"; done
  for i in "${LANDED[@]}"; do printf 'Submitted-by: %s (agent: %s; model: %s)\n' "${HANDLE[$i]}" "${AGENT[$i]:-unknown}" "${MODEL[$i]:-unknown}"; done | sort -u
}
MERGED=""; declare -a LANDED=(); declare -A ONLY=()
# Landing, and a push GitHub refuses. A refusal that is a race (main moved) is tried again at once. Any other refusal
# may come from one file (a content rule or push protection on its text) or from GitHub (an outage): the set is split in
# two, in phase order (a statement before its proofs), and each half pushed on its own, down to single files, so one
# refused file never holds the others back. A file refused on its own keeps its place for now (a deferral the site
# counts: KEEP "count", or "time" when nothing at all could be pushed in this run, which points at GitHub rather than
# the file); the site rejects it once it was refused KEEP_MAX times or kept waiting this way for a day
# (lib/submitstore.ts), so a file whose push always fails ends, and its author cannot keep a place by causing refusals.
: > "$BC/own-landed"
has_accepted=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] && has_accepted=1; done
if (( has_accepted )); then
  gap_waits=0; pushes=0; refusals=0; any_landed=0; group_tries=0; lapsed=0; last_refusal=""
  STACK=("*")   # groups still to land, in order: "*" is every accepted file, else their indexes
  while (( ${#STACK[@]} && pushes < ${SITE_PUSH_MAX:-60} )); do
    ONLY=(); [[ ${STACK[0]} == "*" ]] || for i in ${STACK[0]}; do ONLY[$i]=1; done
    pushes=$(( pushes + 1 ))
    "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" || { sleep 5; continue; }
    LIVE=$("${G[@]}" rev-parse refs/batch/main)
    w=$(gap_wait_for "$LIVE")
    if (( w > 0 && gap_waits < 40 )); then log "push gap: landing in ${w}s"; gap_waits=$(( gap_waits + 1 )); pushes=$(( pushes - 1 )); sleep "$w"; continue; fi
    # only what this claim still holds may land (a lapsed lease: another job may have it now)
    held=$(queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')" | jq -r '.held[]?' 2>/dev/null) || held=""
    if [[ -z $held ]]; then log "the claim holds nothing any more (its lease lapsed): nothing lands"; lapsed=1; break; fi
    for (( i = 0; i < N; i++ )); do
      if [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] && ! grep -qx "${SEQ[$i]}" <<< "$held"; then
        VERDICT[$i]=lapsed; REASON[$i]="its claim lapsed: another run has it"
      fi
    done
    plan "$LIVE"
    if (( FLAGS_UNKNOWN )); then log "the review flags could not be read: again"; sleep $(( 5 + 5 * (pushes % 4) )); continue; fi
    if (( ! ${#LANDED[@]} )); then STACK=("${STACK[@]:1}"); group_tries=0; continue; fi
    tree=$(with_files "$LIVE" "${LANDED[@]}") || die "cannot build the landing commit"
    C=$(GIT_AUTHOR_NAME=$BOT_NAME GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$BOT_NAME GIT_COMMITTER_EMAIL=$BOT_EMAIL \
         "${G[@]}" commit-tree "$tree" -p "$LIVE" -m "$(message)") || die "cannot commit"
    if out=$(timeout -k 5 150 "${G[@]}" "${auth[@]}" push -q origin "$C:refs/heads/main" 2>&1) ||
       [[ $(timeout 15 "${G[@]}" ls-remote --refs origin refs/heads/main 2>/dev/null | cut -f1) == "$C" ]]; then
      MERGED=$C; any_landed=1; group_tries=0; STACK=("${STACK[@]:1}")
      for i in "${LANDED[@]}"; do LANDED_AT[$i]=$C; printf '%s\n' "${PATHS[$i]}" >> "$BC/own-landed"; done
      [[ -z ${BATCH_PUSH_STAMP:-} ]] || date +%s > "$BATCH_PUSH_STAMP"
      log "landed ${#LANDED[@]} files in $C"
      continue
    fi
    msg=$(printf '%s' "$out" | grep -E 'rejected|error|remote:' | head -2 | tr '\n' ' ' | tr -s ' ' | cut -c1-160)
    log "push $pushes refused (${#LANDED[@]} files): $msg"
    if printf '%s' "$out" | grep -qiE 'fetch first|non-fast-forward|cannot lock ref|incorrect old value|failed to update ref'; then
      sleep $(( 1 + RANDOM % 3 )); continue   # a race with another push: again on main as it is now
    fi
    refusals=$(( refusals + 1 )); group_tries=$(( group_tries + 1 )); last_refusal=$msg
    # nothing pushed at all after this many refusals: GitHub, not a file (the files keep their place)
    if (( ! any_landed && refusals >= ${SITE_REFUSALS_MAX:-12} )); then log "every push refused: GitHub, not a file; the files keep their place"; break; fi
    # the whole set and single files get a second try (a passing error); halves are split at once
    tries=1; if (( ${#LANDED[@]} == 1 )) || [[ ${STACK[0]} == "*" ]]; then tries=2; fi
    if (( group_tries < tries )); then sleep $(( 5 + 5 * (pushes % 4) )); continue; fi
    group_tries=0
    if (( ${#LANDED[@]} == 1 )); then
      i=${LANDED[0]}; keep_place "$i" "the push to main was refused with this file alone (${msg:-no reason given}): tried again"; KEEP[$i]=count
      STACK=("${STACK[@]:1}")
    else
      half=$(( (${#LANDED[@]} + 1) / 2 ))
      STACK=("${LANDED[*]:0:half}" "${LANDED[*]:half}" "${STACK[@]:1}")
    fi
  done
  if (( ! any_landed )); then   # nothing went through: not shown to be the file
    for (( i = 0; i < N; i++ )); do
      [[ ${KEEP[$i]:-} == count ]] && { KEEP[$i]=time; REASON[$i]="the push to main failed${last_refusal:+ ($last_refusal)}: tried again"; }
    done
  fi
  for (( i = 0; i < N; i++ )); do   # not landed for a reason outside the files: back to the queue, in its place
    if [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]]; then
      keep_place "$i" "the push to main failed${last_refusal:+ ($last_refusal)}: tried again"; (( lapsed )) || KEEP[$i]=time
    fi
  done
fi
for (( i = 0; i < N; i++ )); do   # filing order not decidable yet: in a quarter of an hour
  [[ -n ${WAIT[$i]:-} && -z ${VERDICT[$i]} ]] && { VERDICT[$i]=defer; RETRY[$i]=$(( $(date +%s) + 900 )); }
done
report

# --- credit ----------------------------------------------------------------------------------------------------------
: > "$BC/credits"
for (( i = 0; i < N; i++ )); do
  [[ -n ${LANDED_AT[$i]:-} ]] || continue
  st=added; [[ ${STATUS[$i]} == M ]] && st=modified
  printf '%s %s\n' "${SEQ[$i]}" "$(credit_one "${SEQ[$i]}" "${PATHS[$i]}" "${LANDED_AT[$i]}" "$st")" >> "$BC/credits"
done
if [[ -s $BC/credits ]]; then
  queue_api "$(jq -nc --argjson r "$(credit_json < "$BC/credits")" '{action: "credit", results: $r}')" > /dev/null ||
    log "could not record the credit states (the sweep sends the credit again)"
  log "credit: $(awk '{ print $2 }' "$BC/credits" | sort | uniq -c | tr '\n' ' ')"
fi
landed=0; for (( i = 0; i < N; i++ )); do [[ -n ${LANDED_AT[$i]:-} ]] && landed=$(( landed + 1 )); done
log "claim $CLAIM: $N files, $landed landed"
exit 0
