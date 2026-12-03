#!/usr/bin/env bash
# tools/site_batch.sh against a local origin, a stub checker, a stub gh and a mock site (tests/mock_site.py): nothing
# while the site is not live; one claim's files checked and landed in ONE "[site]" commit with Receipt and Submitted-by
# lines; outcomes reported; credit sent under the receipt (held for a proof of a fresh statement); filing order against
# pull requests and batches; files received too recently wait; a landing whose report was lost is recognised; a refused
# push sends the files back; the credit sweep. Run: bash tests/test_site_batch.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done

mkdir -p "$fx/bin"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" "$fx/search.json"; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# stub checker (as tests/test_batch_pr.sh): rejected if main has the file, if it says sorry, or a proof without statement
cat > "$fx/check.sh" <<'EOF'
#!/usr/bin/env bash
c=$4; f=$(git -C "$WS" diff --name-only "$c^" "$c")
if git -C "$WS" cat-file -e "HEAD:$f" 2>/dev/null; then echo '{"verdict":"rejected","reason":"already on main"}'; exit 0; fi
if git -C "$WS" show "$c:$f" | grep -q sorry; then echo '{"verdict":"rejected","reason":"uses sorry"}'; exit 0; fi
id=$(basename "$f" .lean); pre=""
case "$f" in proofs/*) pre=statements/$id.lean ;; esac
if [[ -n $pre ]] && ! git -C "$WS" cat-file -e "$c:$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":""}'
EOF
chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"

setup() {   # main: statements/old.lean and statements/s2.lean, long on main; the mock site emptied
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc"* "$MOCK_SITE"/* "$fx/groups"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"
  echo "old" > "$fx/seed/statements/old.lean"; echo "s2" > "$fx/seed/statements/s2.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/tools"; cp "$here/tools/site_batch.sh" "$here/tools/batch_lib.sh" "$fx/repo/tools/"
  echo '{"total_count": 0, "incomplete_results": false, "items": []}' > "$fx/search.json"
  echo true > "$MOCK_SITE/live"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.000Z; }
eh() { printf 'receipt %s %s %s %s' "$@" | sha256sum | cut -d' ' -f1; }   # <seq> <handle> <path> <content>: a receipt's entry hash
claim() {   # "<seq>[/<submission>] <path> <handle> <content>" lines on stdin -> claim.json (received an hour ago; each
  local seq p h c out="" b s sub lines=()   # receipt its own submission "s<seq>" unless one is named; its group: every
  mapfile -t lines   # receipt of that submission named in any claim since setup)
  for l in "${lines[@]}"; do read -r seq _ <<< "$l"; sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; echo "$sub ${seq%%/*}" >> "$fx/groups"; done
  for l in "${lines[@]}"; do
    read -r seq p h c <<< "$l"
    sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; seq=${seq%%/*}
    b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "${AT:-$(ago 3600)}" \
      --arg sub "$sub" --argjson g "$(awk -v s="$sub" '$1 == s { print $2 }' "$fx/groups" | sort -nu | jq -sc '.')" --arg e "$(eh "$seq" "$h" "$p" "$c")" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: $sub, group: $g, agent: "test-agent", model: "test-model", entryHash: $e}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
run() { WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err"; }
bot() {   # git as the batch job's landing identity (author and committer)
  GIT_AUTHOR_NAME="github-actions[bot]" GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
  GIT_COMMITTER_NAME="github-actions[bot]" GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" git "$@"
}
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }

# 1. Not live: nothing is claimed.
setup; echo false > "$MOCK_SITE/live"
run || fail "not live: $(tail -3 "$fx/err")"
! grep -q '"action": "claim"' "$MOCK_SITE/requests.log" || fail "claimed while not live"

# 2. One claim: one [site] commit, outcomes reported, credit sent (a proof of a statement in the same commit is held).
setup
claim <<'EOF'
1 statements/n1.lean alice n1-statement
2/s1 proofs/n1.lean alice proof-of-n1
3 proofs/s2.lean bob proof-of-s2
4 proofs/orphan.lean carol orphan
5 proofs/s2.lean dave another-proof-of-s2
EOF
run || fail "claim: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
[[ $(git --git-dir="$fx/origin.git" rev-parse "$tip^") == "$main0" ]] && ! git --git-dir="$fx/origin.git" rev-parse -q --verify "$tip^2" >/dev/null || fail "not one commit on main"
msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$tip")
grep -qE '^\[site\] 3 files \(claim c[0-9]+\)$' <<< "$msg" || fail "subject: $(head -1 <<< "$msg")"
[[ $(git --git-dir="$fx/origin.git" log -1 --format='%an <%ae> %cn <%ce>' "$tip") == "github-actions[bot] <41898282+github-actions[bot]@users.noreply.github.com> github-actions[bot] <41898282+github-actions[bot]@users.noreply.github.com>" ]] ||
  fail "landing identity: $(git --git-dir="$fx/origin.git" log -1 --format='%an <%ae> %cn <%ce>' "$tip")"
grep -qx "Receipt: 1 statements/n1.lean alice $(eh 1 alice statements/n1.lean n1-statement)" <<< "$msg" &&
  grep -qx "Receipt: 3 proofs/s2.lean bob $(eh 3 bob proofs/s2.lean proof-of-s2)" <<< "$msg" &&
  grep -qx 'Submitted-by: alice (agent: test-agent; model: test-model)' <<< "$msg" || fail "trailers: $msg"
[[ $(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$tip" | sort | tr '\n' ' ') == "proofs/n1.lean proofs/s2.lean statements/n1.lean " ]] || fail "landed files"
[[ $(reported 1) == "landed $tip" && $(reported 3) == "landed $tip" ]] || fail "landed reports: $(cat "$MOCK_SITE/reports.log")"
[[ $(reported 4) == "rejected no statement" ]] || fail "orphan: $(reported 4)"
[[ $(reported 5) == "rejected an earlier receipt (3) has this file" ]] || fail "duplicate: $(reported 5)"
jq -e 'select(.receipt == 1 and .status == "added")' "$MOCK_SITE/verdicts.log" > /dev/null && jq -e 'select(.receipt == 3)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "credit not sent: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
! jq -e 'select(.receipt == 2)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "a proof of a fresh statement was credited at once"
jq -e 'select(.seq == 2 and .credit == "held" and (.due | length > 0))' "$MOCK_SITE/credits.log" > /dev/null &&
  jq -e 'select(.seq == 1 and .credit == "ok")' "$MOCK_SITE/credits.log" > /dev/null || fail "credit states: $(cat "$MOCK_SITE/credits.log")"
tip2=$tip

# 3. Filing order: an earlier open pull request from another author, or an earlier open batch, goes first.
setup
mkdir -p "$fx/b60"; git clone -q "file://$fx/origin.git" "$fx/b60/c"
echo "batch statement" > "$fx/b60/c/statements/n9.lean"
git -C "$fx/b60/c" add -A && git -C "$fx/b60/c" commit -qm b60 && git -C "$fx/b60/c" push -q origin "HEAD:refs/pull/60/head"
jq -n --arg at "$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 1, incomplete_results: false, items: [{number: 60, title: "[batch] n9", user: {login: "frank"}, created_at: $at}]}' > "$fx/search.json"
jq -n --arg early "$(ago 7200)" --arg late "$(ago 60)" \
  '{asOf: "2099-01-01T00:00:00Z", earliest: {"proofs/s2.lean": {pr: 50, by: "eve", since: $early}, "statements/n8.lean": {pr: 70, by: "eve", since: $late}}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
11 proofs/s2.lean bob proof-of-s2
12 statements/n9.lean gina n9
13 statements/n8.lean gina n8
EOF
run || fail "filing order: $(tail -5 "$fx/err")"
[[ $(reported 11) == "defer an earlier open pull request from another author (#50)"* ]] || fail "earlier PR: $(reported 11)"
[[ $(reported 12) == "defer an earlier open batch from another author (#60)"* ]] || fail "earlier batch: $(reported 12)"
jq -e 'select(.seq == 11 and (.retryAt | length > 0))' "$MOCK_SITE/reports.log" > /dev/null || fail "a deferral without its time"
[[ $(reported 13) == landed* ]] || fail "a later pull request held a receipt back: $(reported 13)"

# 3d. Open batches the map does not cover (tools/batch_lib.sh: <map>.missing, a head not read in time; <map>.nohead, no
# head on GitHub). A receipt received after (or in the same second as) such a batch's opening by another author: behind
# a .missing batch it waits, its place kept (SITE_MISSING_HOLD=0: logged only); behind a .nohead one (it cannot land)
# it goes ahead, logged ("would hold"). The batch's own author, and a batch opened after the receipt, hold nothing back.
setup
cat >> "$fx/repo/tools/batch_lib.sh" <<'EOF'
# (test: the map leaves out the batches in $MISSING_BATCHES (listed in <map>.missing) and $NOHEAD_BATCHES (<map>.nohead))
eval "base_$(declare -f build_open_paths)"
build_open_paths() {
  base_build_open_paths "$@" || return 1
  local n k
  for k in missing nohead; do
    local v=MISSING_BATCHES; [[ $k == nohead ]] && v=NOHEAD_BATCHES
    for n in ${!v:-}; do echo "$n" >> "$2.$k"; awk -F'\t' -v n="$n" '$2 != n' "$2" > "$2.t" && mv -f "$2.t" "$2"; done
  done
}
EOF
tie=$(date -u -d "@$(( $(date +%s) - 3000 ))" +%Y-%m-%dT%H:%M:%S)
for n in 62 64 66; do
  rm -rf "$fx/b$n"; mkdir -p "$fx/b$n"; git clone -q "file://$fx/origin.git" "$fx/b$n/c"
  echo "batch $n" > "$fx/b$n/c/statements/m$n.lean"
  git -C "$fx/b$n/c" add -A && git -C "$fx/b$n/c" commit -qm "b$n" && git -C "$fx/b$n/c" push -q origin "HEAD:refs/pull/$n/head"
done
jq -n --arg early "$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ)" --arg late "$(date -u +%Y-%m-%dT%H:%M:%SZ)" --arg tie "${tie}Z" \
  '{total_count: 3, incomplete_results: false, items: [{number: 62, title: "[batch] m62", user: {login: "Frank"}, created_at: $early},
    {number: 64, title: "[batch] m64", user: {login: "eve"}, created_at: $late}, {number: 66, title: "[batch] m66", user: {login: "eve"}, created_at: $tie}]}' > "$fx/search.json"
claim <<'EOF'
23 statements/x1.lean gina x1
24 statements/x2.lean frank x2
EOF
MISSING_BATCHES="62 64" run || fail "missing batches: $(tail -5 "$fx/err")"
[[ $(reported 23) == "defer an open batch from another author opened before this file was received (#62) could not be read yet"* ]] ||
  fail "a receipt went ahead of an earlier open batch the map could not read: $(reported 23)"
jq -e 'select(.seq == 23 and (.retryAt | length > 0) and (has("keep") | not))' "$MOCK_SITE/reports.log" > /dev/null || fail "missing batches: the wait has no retry time, or a keep"
[[ $(reported 24) == landed* ]] || fail "a .missing batch held back its own author, or one opened later held back a receipt: $(reported 24)"
# the same second as the receipt: the batch first
AT="${tie}.400Z" claim <<'EOF'
25 statements/x3.lean gina x3
EOF
MISSING_BATCHES="66" run || fail "missing batch, a tie: $(tail -5 "$fx/err")"
[[ $(reported 25) == "defer an open batch from another author opened before this file was received (#66)"* ]] || fail "missing batch, a tie: $(reported 25)"
# no head on GitHub: logged, and the receipt goes ahead
echo "26 statements/x4.lean gina x4" | claim
NOHEAD_BATCHES="62 64" run || fail "no-head batches: $(tail -5 "$fx/err")"
[[ $(reported 26) == landed* ]] || fail "a batch with no head held a receipt back: $(reported 26)"
grep -qx '[0-9:]* would hold: 26 statements/x4.lean behind batch #62 (head missing or unrelated to main: it cannot land)' "$fx/err" || fail "no-head batches: not logged: $(grep -i hold "$fx/err")"
! grep -q 'would hold: [0-9]* [^ ]* behind batch #64' "$fx/err" || fail "no-head batches: a batch opened after the receipt logged"
# SITE_MISSING_HOLD=0: a .missing batch is only logged too
echo "27 statements/x5.lean gina x5" | claim
MISSING_BATCHES="62" SITE_MISSING_HOLD=0 run || fail "missing batches, no hold: $(tail -5 "$fx/err")"
[[ $(reported 27) == landed* ]] || fail "SITE_MISSING_HOLD=0 held a receipt: $(reported 27)"
grep -qx '[0-9:]* would hold: 27 statements/x5.lean behind batch #62 (not read in time)' "$fx/err" || fail "missing batches, no hold: not logged: $(grep -i hold "$fx/err")"
# a held receipt that has waited longer than SITE_MISSING_HOLD_HOURS: no longer held (an error is logged)
AT=$(ago 7200) claim <<'EOF'
28 statements/x6.lean gina x6
EOF
MISSING_BATCHES="62" SITE_MISSING_HOLD_HOURS=1 run || fail "missing batch, bound: $(tail -5 "$fx/err")"
[[ $(reported 28) == landed* ]] || fail "an unread batch held a receipt past SITE_MISSING_HOLD_HOURS: $(reported 28)"
grep -q 'error: receipt 28 (statements/x6.lean) has waited over 1 h; batch #62 is still not read' "$fx/err" || fail "missing batch, bound: no error logged"
# an opening time that cannot be read counts as earlier
jq '.items[0].created_at = "not a time"' "$fx/search.json" > "$fx/search.t" && mv -f "$fx/search.t" "$fx/search.json"
AT=$(ago 600) claim <<'EOF'
29 statements/x7.lean gina x7
EOF
MISSING_BATCHES="62" run || fail "missing batch, unreadable time: $(tail -5 "$fx/err")"
[[ $(reported 29) == "defer an open batch from another author opened before this file was received (#62)"* ]] || fail "an unread batch with an unreadable opening time did not hold: $(reported 29)"
rm -rf "$fx/b62" "$fx/b64" "$fx/b66"
# a batch whose head shares no history with main (an orphan commit force-pushed to it) can never land: the real map
# lists it as one that cannot land, and it holds nothing back (logged)
setup
o=$(mktemp -d); git init -q -b x "$o/c"; echo "orphan" > "$o/c/m68.lean"; git -C "$o/c" add -A && git -C "$o/c" commit -qm orphan
git -C "$o/c" push -q "file://$fx/origin.git" "HEAD:refs/pull/68/head"; rm -rf "$o"
jq -n --arg early "$(date -u -d "@$(( $(date +%s) - 7200 ))" +%Y-%m-%dT%H:%M:%SZ)" \
  '{total_count: 1, incomplete_results: false, items: [{number: 68, title: "[batch] orphan", user: {login: "mallory"}, created_at: $early}]}' > "$fx/search.json"
echo "30 statements/x8.lean gina x8" | claim
run || fail "orphan batch: $(tail -5 "$fx/err")"
[[ $(reported 30) == landed* ]] || fail "a batch sharing no history with main held a receipt: $(reported 30)"
grep -qx '[0-9:]* would hold: 30 statements/x8.lean behind batch #68 (head missing or unrelated to main: it cannot land)' "$fx/err" || fail "orphan batch: not logged as one that cannot land: $(grep -i 'hold\|cannot land' "$fx/err")"

# 3b. Filed early (the pull requests' rule): a proof received before its statement reached main is rejected, whether
# the statement landed since (late) or comes in this claim from another submission (n7); a proof of a statement long on
# main (s2), or one in its own submission (n1 above), is not.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; echo "late" > "$d/c/statements/late.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "late statement" && git -C "$d/c" push -q origin main; rm -rf "$d"
claim <<'EOF'
91 proofs/late.lean alice proof-of-late
92 statements/n7.lean alice n7
93 proofs/n7.lean bob proof-of-n7
94 proofs/s2.lean carol proof-of-s2
EOF
run || fail "filed early: $(tail -5 "$fx/err")"
[[ $(reported 91) == "rejected filed early: received before its prerequisite statements/late.lean was on main"* ]] || fail "filed early (landed since): $(reported 91)"
[[ $(reported 93) == "rejected filed early: received before its prerequisite statements/n7.lean"* ]] || fail "filed early (another submission): $(reported 93)"
[[ $(reported 92) == landed* && $(reported 94) == landed* ]] || fail "filed early held back others: $(reported 92) / $(reported 94)"
# the same proof sent again (a new receipt, received after the statement reached main) is not filed early
AT=$(ago 0) claim <<'EOF'
95 proofs/late.lean alice proof-of-late
EOF
run || fail "sent again: $(tail -5 "$fx/err")"
[[ $(reported 95) == landed* ]] || fail "sent again after the statement: $(reported 95)"

# 3c. A statement and its proof sent together (one submission): the statement lands while the proof waits (an earlier
# pull request on its path); claimed again alone, the proof is not filed early (its statement came in its own
# submission, in an earlier claim: the landing's Receipt: line names one of the submission's receipts). A proof whose
# statement landed from ANOTHER submission in an earlier claim still is.
setup
jq -n --arg early "$(ago 7200)" '{asOf: "2099-01-01T00:00:00Z", earliest: {"proofs/q1.lean": {pr: 50, by: "eve", since: $early}}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
301/sQ statements/q1.lean alice q1
302/sQ proofs/q1.lean alice proof-of-q1
303 statements/q5.lean alice q5
EOF
run || fail "same submission, run 1: $(tail -5 "$fx/err")"
[[ $(reported 301) == landed* && $(reported 302) == "defer an earlier open pull request from another author (#50)"* && $(reported 303) == landed* ]] ||
  fail "same submission, run 1: $(reported 301) / $(reported 302) / $(reported 303)"
echo '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
302/sQ proofs/q1.lean alice proof-of-q1
304 proofs/q5.lean bob proof-of-q5
EOF
run || fail "same submission, run 2: $(tail -5 "$fx/err")"
[[ $(reported 302) == landed* ]] || fail "a proof sent with its statement, claimed after the statement landed, was filed early: $(reported 302)"
[[ $(reported 304) == "rejected filed early: received before its prerequisite statements/q5.lean was on main"* ]] || fail "another submission's statement: $(reported 304)"

# 4. A list of open pull requests not yet newer than the files: they go back to the queue.
setup; echo '{"asOf": "2026-11-30T00:00:00Z", "earliest": {}}' > "$MOCK_SITE/earliest.json"
echo "21 statements/w1.lean alice w1" | claim
run || fail "wait: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" && $(reported 21) == "defer the list of open pull requests is not yet newer"* ]] || fail "wait: $(reported 21)"

# 4b. The merger's listing start time (listedFrom) before the file was received: it waits, however late the list.
setup; jq -n --arg f "$(ago 7200)" '{asOf: "2099-01-01T00:00:00Z", listedFrom: $f, earliest: {}}' > "$MOCK_SITE/earliest.json"
echo "22 statements/w2.lean alice w2" | claim
run || fail "listedFrom: $(tail -5 "$fx/err")"
[[ $(reported 22) == "defer the list of open pull requests is not yet newer"* ]] || fail "listedFrom: $(reported 22)"

# 5. Landed earlier, its report lost: recognised by its Receipt line, reported landed, nothing new pushed.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "r7" > "$d/c/statements/r7.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c1)\n\nReceipt: 7 statements/r7.lean alice')" && git -C "$d/c" push -q origin main
earlier=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
echo "7 statements/r7.lean alice r7" | claim
run || fail "recovery: $(tail -5 "$fx/err")"
[[ $(reported 7) == "landed $earlier" && $(git --git-dir="$fx/origin.git" rev-parse main) == "$earlier" ]] || fail "recovery: $(reported 7)"

# 5b. Landed earlier as a shorter proof (its report lost), and main changed since: still recognised, credited as a
# replacement ("modified"), not as a new solve.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; mkdir -p "$d/c/proofs"; printf '%s' "long proof of s2" > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && git -C "$d/c" commit -qm "s2 proof" && git -C "$d/c" push -q origin main
printf '%s' "short" > "$d/c/proofs/s2.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c2)\n\nReceipt: 8 proofs/s2.lean alice')" && git -C "$d/c" push -q origin main
shorter=$(git -C "$d/c" rev-parse HEAD)
printf '%s' "even shorter" > "$d/c/proofs/s2.lean"; git -C "$d/c" commit -qam "replaced again" && git -C "$d/c" push -q origin main; rm -rf "$d"
echo "8 proofs/s2.lean alice short" | claim
run || fail "recovery of a replacement: $(tail -5 "$fx/err")"
[[ $(reported 8) == "landed $shorter" ]] || fail "recovery of a replacement: $(reported 8)"
jq -e 'select(.receipt == 8 and .status == "modified")' "$MOCK_SITE/verdicts.log" > /dev/null || fail "a recovered replacement credited as new: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"

# 5a. A Receipt: line in anything but the job's own landing commit is not believed (no landing recognised, no credit):
# a commit by someone else with a [site] subject, and one by the job's identity under another subject.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"
printf '%s' "forged" > "$d/c/statements/fg1.lean"; git -C "$d/c" add -A
GIT_AUTHOR_NAME=mallory GIT_AUTHOR_EMAIL=m@m git -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c9)\n\nReceipt: 9 statements/fg1.lean mallory')"
printf '%s' "forged2" > "$d/c/statements/fg2.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf 'fg2 (#123)\n\nReceipt: 10 statements/fg2.lean mallory')"
git -C "$d/c" push -q origin main; rm -rf "$d"
claim <<'EOF'
9 statements/fg1.lean mallory forged
10 statements/fg2.lean mallory forged2
EOF
run || fail "forged receipt lines: $(tail -5 "$fx/err")"
[[ $(reported 9) == "rejected already on main" && $(reported 10) == "rejected already on main" ]] || fail "a forged Receipt line was believed: $(reported 9) / $(reported 10)"
! jq -e 'select(.receipt == 9 or .receipt == 10)' "$MOCK_SITE/verdicts.log" > /dev/null 2>&1 || fail "a forged Receipt line was credited"

# 5f. A receipt number that already landed on main for another file (the site's database restored): the run stops,
# nothing lands, nothing is reported.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c4)\n\nReceipt: 12 statements/rs1.lean alice')" && git -C "$d/c" push -q origin main; rm -rf "$d"
before=$(git --git-dir="$fx/origin.git" rev-parse main)
claim <<'EOF'
12 statements/rs2.lean bob second
13 statements/rs3.lean bob third
EOF
rc=0; run || rc=$?
[[ $rc == 5 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$before" && ! -s $MOCK_SITE/reports.log ]] || fail "a reused receipt number: rc $rc, $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
grep -q "receipt numbers are reused" "$fx/err" || fail "a reused receipt number: $(tail -2 "$fx/err")"
# the same number for the same path but other bytes: reused too
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c5)\n\nReceipt: 12 statements/rs1.lean alice')" && git -C "$d/c" push -q origin main; rm -rf "$d"
echo "12 statements/rs1.lean bob other-bytes" | claim
rc=0; run || rc=$?
[[ $rc == 5 ]] || fail "a reused receipt number (same path, other bytes): rc $rc"

# 5g. After a restore, the same number for the SAME public file to another author (Bob sent Alice's landed file again
# and got her old number): not Alice's landing recognised as Bob's (no report, no credit to Bob); the run stops. By the
# entry hash on the landing's Receipt: line, and by the author on a line from before the hashes.
for line in "Receipt: 12 statements/rs1.lean alice $(eh 12 alice statements/rs1.lean first)" "Receipt: 12 statements/rs1.lean alice"; do
  setup
  d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
  bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c6)\n\n%s' "$line")" && git -C "$d/c" push -q origin main; rm -rf "$d"
  before=$(git --git-dir="$fx/origin.git" rev-parse main)
  echo "12 statements/rs1.lean bob first" | claim
  rc=0; run || rc=$?
  [[ $rc == 5 && $(git --git-dir="$fx/origin.git" rev-parse main) == "$before" && ! -s $MOCK_SITE/reports.log && ! -s $MOCK_SITE/verdicts.log ]] ||
    fail "another author under a reused number for the same file ($line): rc $rc, $(cat "$MOCK_SITE/reports.log" "$MOCK_SITE/verdicts.log" 2>/dev/null)"
done
# the same author and file under a reused number, but another receipt (another entry hash): reused too
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c7)\n\nReceipt: 12 statements/rs1.lean alice %s' "$(eh 99 alice statements/rs1.lean first)")" && git -C "$d/c" push -q origin main; rm -rf "$d"
echo "12 statements/rs1.lean alice first" | claim
rc=0; run || rc=$?
[[ $rc == 5 && ! -s $MOCK_SITE/reports.log ]] || fail "another receipt (entry hash) under the same number: rc $rc"
# its own landing (the same entry hash), its report lost: recognised and credited as before
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "first" > "$d/c/statements/rs1.lean"; git -C "$d/c" add -A
bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c8)\n\nReceipt: 12 statements/rs1.lean alice %s' "$(eh 12 alice statements/rs1.lean first)")" && git -C "$d/c" push -q origin main
own=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
echo "12 statements/rs1.lean alice first" | claim
run || fail "own landing by entry hash: $(tail -3 "$fx/err")"
[[ $(reported 12) == "landed $own" ]] && jq -e 'select(.receipt == 12)' "$MOCK_SITE/verdicts.log" > /dev/null 2>&1 || fail "own landing by entry hash: $(reported 12)"

# 5c. A statement deferred by the filing order holds its proof in the same claim back with it.
setup
jq -n --arg early "$(ago 7200)" '{asOf: "2099-01-01T00:00:00Z", earliest: {"statements/n5.lean": {pr: 55, by: "eve", since: $early}}}' > "$MOCK_SITE/earliest.json"
claim <<'EOF'
51 statements/n5.lean alice n5
52/s51 proofs/n5.lean alice proof-of-n5
EOF
run || fail "deferred statement: $(tail -5 "$fx/err")"
[[ $(reported 51) == defer* && $(reported 52) == "defer its statements/n5.lean waits" && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "deferred statement: $(reported 51) / $(reported 52)"

# 5e. A statement landed earlier (its report lost) and its proof in the same claim: the proof lands on it.
setup
d=$(mktemp -d); git clone -q "file://$fx/origin.git" "$d/c"; printf '%s' "n6" > "$d/c/statements/n6.lean"
git -C "$d/c" add -A && bot -C "$d/c" commit -qm "$(printf '[site] 1 files (claim c3)\n\nReceipt: 71 statements/n6.lean alice')" && git -C "$d/c" push -q origin main
earlier=$(git -C "$d/c" rev-parse HEAD); rm -rf "$d"
claim <<'EOF'
71 statements/n6.lean alice n6
72/s71 proofs/n6.lean alice proof-of-n6
EOF
run || fail "recovered statement: $(tail -5 "$fx/err")"
[[ $(reported 71) == "landed $earlier" && $(reported 72) == "landed $(git --git-dir="$fx/origin.git" rev-parse main)" && $(git --git-dir="$fx/origin.git" rev-parse main) != "$earlier" ]] || fail "recovered statement: $(reported 71) / $(reported 72)"

# 5d. The claim lapsed (another run took its files): nothing lands.
setup; touch "$MOCK_SITE/lapsed"
echo "61 statements/l1.lean alice l1" | claim
run || fail "lapsed: $(tail -5 "$fx/err")"
[[ $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "a lapsed claim landed"

# 6. GitHub refuses the push: the accepted files go back to the queue, keeping their receipt (a deferral, not a fault:
# the author did nothing wrong).
setup
printf '#!/bin/sh\necho "remote: internal error" >&2; exit 1\n' > "$fx/origin.git/hooks/pre-receive"; chmod +x "$fx/origin.git/hooks/pre-receive"
echo "31 statements/p1.lean alice p1" | claim
sleep() { :; }; export -f sleep
run || fail "refused push: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"
[[ $(reported 31) == "defer the push to main failed"* && $(git --git-dir="$fx/origin.git" rev-parse main) == "$main0" ]] || fail "refused push: $(reported 31)"
jq -e 'select(.seq == 31 and (.retryAt | length > 0))' "$MOCK_SITE/reports.log" > /dev/null || fail "refused push: no retry time"
# nothing could be pushed at all: kept by time only (GitHub, not shown to be the file), which the site bounds to a day
jq -e 'select(.seq == 31 and .keep == "time")' "$MOCK_SITE/reports.log" > /dev/null || fail "refused push: not a kept place: $(cat "$MOCK_SITE/reports.log")"

# every push refused (GitHub down) with several files: none is blamed, the run stops after SITE_REFUSALS_MAX refusals
setup
printf '#!/bin/sh\necho "remote: internal error" >&2; exit 1\n' > "$fx/origin.git/hooks/pre-receive"; chmod +x "$fx/origin.git/hooks/pre-receive"
claim <<'EOF'
38 statements/u1.lean alice u1
39 statements/u2.lean bob u2
40 statements/u3.lean carol u3
41 proofs/s2.lean dave proof-of-s2
EOF
sleep() { :; }; export -f sleep
SITE_REFUSALS_MAX=6 run || fail "all refused: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"
for s in 38 39 40 41; do jq -e --argjson s $s 'select(.seq == $s and .outcome == "defer" and .keep == "time")' "$MOCK_SITE/reports.log" > /dev/null || fail "all refused: receipt $s: $(reported $s)"; done
(( $(grep -cE 'push [0-9]+ refused' "$fx/err") == 6 )) && grep -q 'every push refused' "$fx/err" || fail "all refused: $(grep -cE 'push [0-9]+ refused' "$fx/err") pushes refused"

# 6a. One file GitHub refuses (a content rule): the claim is split until that file is alone; every other file lands
# (a statement with its proof, in order), the refused one keeps its place as a counted deferral (the site rejects it
# after KEEP_MAX of them); nothing else waits for it.
setup
cat > "$fx/origin.git/hooks/pre-receive" <<'EOF'
#!/bin/sh
while read -r old new ref; do
  for f in $(git diff --name-only "$old" "$new"); do
    if git show "$new:$f" | grep -q POISON; then echo "remote: error: GH013: Repository rule violations found for $f" >&2; exit 1; fi
  done
done
EOF
chmod +x "$fx/origin.git/hooks/pre-receive"
claim <<'EOF'
32 statements/q2.lean alice q2
33/s32 proofs/q2.lean alice proof-of-q2
34 statements/q3.lean mallory POISON
35 statements/q4.lean carol q4
36 proofs/s2.lean dave proof-of-s2
37/s34 proofs/q3.lean mallory proof-of-q3
EOF
sleep() { :; }; export -f sleep
run || fail "one refused file: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive"
for s in 32 33 35 36; do [[ $(reported $s) == landed* ]] || fail "one refused file held back receipt $s: $(reported $s)"; done
[[ $(reported 34) == "defer the push to main was refused with this file alone"*"GH013"* ]] || fail "the refused file: $(reported 34)"
jq -e 'select(.seq == 34 and .keep == "count")' "$MOCK_SITE/reports.log" > /dev/null || fail "the refused file is not a counted deferral"
[[ $(reported 37) == "defer its statements/q3.lean waits" ]] || fail "the refused statement's proof: $(reported 37)"
! jq -e 'select(.seq != 34 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "an innocent file was counted"
! git --git-dir="$fx/origin.git" cat-file -e main:statements/q3.lean 2>/dev/null || fail "the refused file landed"
git --git-dir="$fx/origin.git" log --format=%s "$main0..main" | grep -qvE '^\[site\] [0-9]+ files \(claim c[0-9]+\)$' && fail "a landing commit not of the job's form"
for s in 32 33 35 36; do grep -q "^Receipt: $s " <(git --git-dir="$fx/origin.git" log --format=%B "$main0..main") || fail "no Receipt line for $s"; done

# 6c. A split push: the statement lands in one push, another commit changes it on main, then its proof's push comes.
# What this run landed is no change under its checks only while main holds the version it checked: changed since, the
# proof (checked against the old statement) does not land; it goes back in its place to be checked again (no keep).
setup
cat > "$fx/origin.git/hooks/pre-receive" <<'EOF'
#!/bin/sh
while read -r old new ref; do
  for f in $(git diff --name-only "$old" "$new"); do
    if git show "$new:$f" | grep -q POISON; then echo "remote: error: GH013: Repository rule violations found for $f" >&2; exit 1; fi
  done
done
EOF
cat > "$fx/origin.git/hooks/post-receive" <<EOF
#!/bin/sh
# right after the statement lands: someone else's commit changes it on main
while read -r old new ref; do
  [ "\$ref" = refs/heads/main ] && [ ! -e "$fx/r1-changed" ] || continue
  git cat-file -e "\$new:statements/r1.lean" 2>/dev/null && ! git cat-file -e "\$old:statements/r1.lean" 2>/dev/null || continue
  touch "$fx/r1-changed"
  b=\$(echo "r1, corrected by someone else" | git hash-object -w --stdin)
  GIT_INDEX_FILE="$fx/r1.idx" git read-tree "\$new" && GIT_INDEX_FILE="$fx/r1.idx" git update-index --cacheinfo "100644,\$b,statements/r1.lean" &&
    c=\$(GIT_INDEX_FILE="$fx/r1.idx" git write-tree) && c=\$(git commit-tree "\$c" -p "\$new" -m "a pull request changes r1") &&
    git update-ref refs/heads/main "\$c" "\$new"
  rm -f "$fx/r1.idx"
done
EOF
chmod +x "$fx/origin.git/hooks/pre-receive" "$fx/origin.git/hooks/post-receive"; rm -f "$fx/r1-changed"
claim <<'EOF'
51 statements/r1.lean alice r1
52/s51 proofs/r1.lean alice proof-of-r1
53 statements/r9.lean mallory POISON
EOF
sleep() { :; }; export -f sleep
run || fail "changed after it landed: $(tail -5 "$fx/err")"
unset -f sleep; rm -f "$fx/origin.git/hooks/pre-receive" "$fx/origin.git/hooks/post-receive"
[[ -e $fx/r1-changed && $(reported 51) == landed* ]] || fail "changed after it landed: the statement did not land first: $(reported 51)"
[[ $(reported 52) == "defer statements/r1.lean changed on main after it landed"* ]] || fail "a proof landed on a statement changed after its check: $(reported 52)"
! git --git-dir="$fx/origin.git" cat-file -e main:proofs/r1.lean 2>/dev/null || fail "the proof is on main"
! jq -e 'select(.seq == 52 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "changed after it landed: a keep for the proof"

# 6b. Main moves under the check (a proof's statement changes; another file's path is taken by a pull request): not the
# author's doing, so both keep their receipts (deferred and checked again), nothing lands.
setup
cat > "$fx/check-moving.sh" <<EOF
#!/usr/bin/env bash
if [[ ! -f "$fx/moved" ]]; then
  touch "$fx/moved"; d=\$(mktemp -d); git clone -q "file://$fx/origin.git" "\$d/c"
  echo "s2 changed" > "\$d/c/statements/s2.lean"; echo "theirs" > "\$d/c/statements/m2.lean"
  git -C "\$d/c" add -A && git -C "\$d/c" commit -qm "a pull request" && git -C "\$d/c" push -q origin main; rm -rf "\$d"
fi
exec bash "$fx/check.sh" "\$@"
EOF
rm -f "$fx/moved"
claim <<'EOF'
81 proofs/s2.lean bob proof-of-s2
82 statements/m2.lean gina mine
EOF
CHECK="$fx/check-moving.sh" run || fail "main moved: $(tail -5 "$fx/err")"
[[ $(reported 81) == "defer statements/s2.lean changed on main while this file was checked"* ]] || fail "main moved (statement): $(reported 81)"
[[ $(reported 82) == "defer statements/m2.lean changed on main while this file was checked"* ]] || fail "main moved (path): $(reported 82)"
[[ $(git --git-dir="$fx/origin.git" log -1 --format=%s main) == "a pull request" ]] || fail "main moved: something landed"

# 7. The credit sweep: a landed file whose statement is old is credited; a proof of a fresh statement stays held.
setup
claim <<'EOF'
41 statements/f1.lean alice f1
42/s41 proofs/f1.lean alice proof-of-f1
43 proofs/s2.lean bob proof-of-s2
EOF
run || fail "sweep setup: $(tail -5 "$fx/err")"
tip=$(git --git-dir="$fx/origin.git" rev-parse main)
rm -f "$MOCK_SITE/verdicts.log" "$MOCK_SITE/credits.log"
jq -n --arg c "$tip" '[{seq: 42, path: "proofs/f1.lean", landedSha: $c}, {seq: 43, path: "proofs/s2.lean", landedSha: $c}]' > "$MOCK_SITE/owed.json"
run --sweep || fail "sweep: $(tail -5 "$fx/err")"
jq -e 'select(.receipt == 43)' "$MOCK_SITE/verdicts.log" > /dev/null && ! jq -e 'select(.receipt == 42)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "sweep credit: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
jq -e 'select(.seq == 43 and .credit == "ok")' "$MOCK_SITE/credits.log" > /dev/null && jq -e 'select(.seq == 42 and .credit == "held")' "$MOCK_SITE/credits.log" > /dev/null || fail "sweep states: $(cat "$MOCK_SITE/credits.log")"
HOLD_HOURS=0 run --sweep || fail "sweep due: $(tail -5 "$fx/err")"
jq -e 'select(.receipt == 42)' "$MOCK_SITE/verdicts.log" > /dev/null || fail "held credit not sent once due"

echo
if (( FAILS == 0 )); then echo "site batch: all checks passed"; else echo "site batch: $FAILS FAILED"; exit 1; fi
