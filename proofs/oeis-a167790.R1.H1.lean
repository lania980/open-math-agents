import OMAReductions.R_oeis_a167790_R1

/-!
# Divisibility of prime prefix sums for the first 500 primes

The finite range was registered by @goldjoshua81-dev. On the public step board
@albenweeks independently reported the largest required prefix index (13443)
and a memory obstacle when checking all prime gaps. The certificates below
check disjoint intervals with a primorial gcd test and the exact running count
and sum. All concrete calculations are evaluated by the Lean kernel.
-/

namespace A167790Certificate

open OMA.S_oeis_a167790

private def modulus : ℕ := 1719620105458406433483340568317543019584575635895742560438771105058321655238562613083979651479555788009994557822024565226932906295208262756822275663694110

set_option maxRecDepth 4000 in
private theorem modulus_eq : modulus = primorial 381 := by decide +kernel

/-- For the largest endpoint the square root is below 382. -/
private def primeFlag (n : ℕ) : Bool :=
  if n ≤ 381 then decide n.Prime else decide (n.gcd modulus = 1)

set_option maxRecDepth 4000 in
private theorem primeFlag_eq {n : ℕ} (hn : n < 145268) :
    primeFlag n = true ↔ n.Prime := by
  unfold primeFlag
  split
  · simp
  next h =>
    simp only [decide_eq_true_eq]
    rw [← Nat.coprime_iff_gcd_eq_one, modulus_eq]
    constructor
    · intro hcop
      by_contra hcomp
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
      have hle : n.minFac ≤ 381 := by
        by_contra! hbig
        have h := Nat.mul_self_le_mul_self (show 382 ≤ n.minFac by omega)
        nlinarith only [h,hsq,hn]
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_primorial_iff.mpr hle)
      exact hp.ne_one <| Nat.dvd_one.mp (hcop.gcd_eq_one ▸ hd)
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr fun hd => h (hp.dvd_primorial_iff.mp hd)

private theorem rowPrime {p : ℕ} (h : p < 145268) (v : primeFlag p = true) : p.Prime :=
  (primeFlag_eq h).1 v

private def bump (n : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if primeFlag n then (s.1 + 1, s.2 + n) else s

private noncomputable def exactAt (n : ℕ) : ℕ × ℕ :=
  (Nat.count Nat.Prime n, primePrefixSum (Nat.count Nat.Prime n))

private theorem bump_exact {n : ℕ} (hn : n < 145268) :
    bump n (exactAt n) = exactAt (n + 1) := by
  by_cases hp : n.Prime
  · have hb := (primeFlag_eq hn).2 hp
    simp only [bump, hb, if_true, exactAt, Nat.count_succ, hp, if_true,
      primePrefixSum, Finset.sum_range_succ, prime, Nat.add_sub_cancel, Nat.nth_count hp]
  · have hb : primeFlag n = false := Bool.eq_false_iff.mpr fun e => hp ((primeFlag_eq hn).1 e)
    simp [bump, hb, exactAt, Nat.count_succ, hp]

private def hint (n code : ℕ) : ℕ × ℕ :=
  if n % 2 = 0 then (2, code)
  else if n % 3 = 0 then (3, code)
  else if n % 5 = 0 then (5, code)
  else if n % 7 = 0 then (7, code)
  else let b := code % 256
       (if b = 0 then 0 else 2*b+1, code / 256)

/-- A zero hint proposes primality, checked by membership in a number
coprime to the primorial. Every other hint must be a proper divisor. -/
private def mark (n code product : ℕ) : Option (Bool × ℕ) :=
  if n ≤ 381 then some (decide n.Prime, code)
  else
    let (d,rest) := hint n code
    if d = 0 then
      if product % n = 0 then some (true,rest) else none
    else if 1 < d ∧ d < n ∧ n % d = 0 then some (false,rest) else none

private theorem mark_sound {n code product b rest} (hn : n < 145268)
    (hc : product.Coprime modulus) (hm : mark n code product = some (b,rest)) :
    (b = true ↔ n.Prime) := by
  unfold mark at hm
  split at hm
  · simp only [Option.some.injEq, Prod.mk.injEq] at hm
    rw [← hm.1]
    simp
  next hb =>
    generalize hp : hint n code = dt at hm
    rcases dt with ⟨d,tail⟩
    dsimp only at hm
    split at hm
    · split at hm
      next hdiv =>
        cases hm
        have hcop := hc.of_dvd_left (Nat.dvd_of_mod_eq_zero hdiv)
        have flag : primeFlag n = true := by simp [primeFlag,hb,hcop.gcd_eq_one]
        exact ⟨fun _ => (primeFlag_eq hn).1 flag, fun _ => rfl⟩
      · contradiction
    · split at hm
      next hdiv =>
        cases hm
        have hd := Nat.dvd_of_mod_eq_zero hdiv.2.2
        have hnp : ¬ n.Prime := fun pp =>
          (pp.eq_one_or_self_of_dvd d hd).elim (by omega) (by omega)
        simp [hnp]
      · contradiction

/-- The distance to the next residue coprime to 210, indexed by n modulo 210. -/
private def gapCode (r : ℕ) : ℕ := (949029633849274441179326850566877224489437436430170341229421292113017502616081697885041390372507231675893508255106488655351381839831571957314785404311995344598246601311940199937990965834380723949265688880050054851757579771095772461669789677173453851041 >>> (4*r)) % 16

private def jumpSize (n : ℕ) : ℕ := if n ≤ 7 then 1 else gapCode (n%210)

private theorem gaps : ∀ r : Fin 210, 1 ≤ gapCode r.val ∧ gapCode r.val ≤ 10 ∧
    ∀ j : Fin 10, 0 < j.val → j.val < gapCode r.val →
      (r.val+j.val)%2=0 ∨ (r.val+j.val)%3=0 ∨ (r.val+j.val)%5=0 ∨ (r.val+j.val)%7=0 := by
  decide +kernel

private theorem no_prime_skipped {n j : ℕ} (hj : 0 < j) (h : j < jumpSize n) :
    ¬(n+j).Prime := by
  unfold jumpSize at h
  split at h
  · omega
  next hgt =>
    have g := gaps ⟨n%210,Nat.mod_lt _ (by decide)⟩
    have hj' : j < 10 := h.trans_le g.2.1
    rcases g.2.2 ⟨j,hj'⟩ hj h with h2|h3|h5|h7
    all_goals
      simp only at *
      intro hp
      first
      | exact (hp.eq_one_or_self_of_dvd 2 (by omega)).elim (by omega) (by omega)
      | exact (hp.eq_one_or_self_of_dvd 3 (by omega)).elim (by omega) (by omega)
      | exact (hp.eq_one_or_self_of_dvd 5 (by omega)).elim (by omega) (by omega)
      | exact (hp.eq_one_or_self_of_dvd 7 (by omega)).elim (by omega) (by omega)

private theorem no_change (n k : ℕ) (lim : n+k ≤ 145268)
    (h : ∀ j < k, ¬(n+j).Prime) : exactAt (n+k) = exactAt n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := h k (by omega)
    have hb := bump_exact (n:=n+k) (by omega)
    have hf : primeFlag (n+k) = false := Bool.eq_false_iff.mpr fun e =>
      hp ((primeFlag_eq (by omega : n+k<145268)).1 e)
    rw [show n+(k+1)=(n+k)+1 by omega, ← hb]
    simpa [bump,hf] using ih (by omega) (fun j hj => h j (by omega))

private theorem after_gap {n d : ℕ} (h₁ : 1 ≤ d) (hg : d ≤ jumpSize n)
    (lim : n+d ≤ 145268) : exactAt (n+d) = exactAt (n+1) := by
  rw [show n+d=(n+1)+(d-1) by omega]
  apply no_change _ _ (by omega)
  intro j hj
  rw [show n+1+j=n+(j+1) by omega]
  exact no_prime_skipped (by omega) (by omega)

/-- The last step may stop in the middle of the wheel gap. -/
private def wheelWalk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, n, stop, _, _, count, total =>
    if n=stop then some (count,total) else none
  | k+1, n, stop, word, product, count, total =>
      if n < stop then
        let next := n + min (stop-n) (jumpSize n)
        match mark n word product with
        | none => none
        | some (true,tail) => wheelWalk k next stop tail product (count+1) (total+n)
        | some (false,tail) => wheelWalk k next stop tail product count total
      else if n=stop then some (count,total) else none

private theorem wheel_sound {k n stop word product count total : ℕ} {v : ℕ × ℕ}
    (hh : exactAt n = (count,total)) (hc : product.Coprime modulus)
    (hv : wheelWalk k n stop word product count total = some v) (hk : stop ≤ 145268) :
    exactAt stop = v := by
  induction k generalizing n word count total with
  | zero =>
    rw [wheelWalk] at hv
    split at hv
    next h => subst stop; simpa [hh] using hv
    · contradiction
  | succ k ih =>
    rw [wheelWalk] at hv
    split at hv
    next hlt =>
      let d := min (stop-n) (jumpSize n)
      have one : 1 ≤ jumpSize n := by
        unfold jumpSize
        split
        · decide
        · exact (gaps ⟨n%210,Nat.mod_lt _ (by decide)⟩).1
      have gd := after_gap (n:=n) (d:=d) (by dsimp [d]; omega) (min_le_right _ _)
        (by dsimp [d]; omega)
      cases hm : mark n word product with
      | none => simp [hm] at hv
      | some v' =>
        rcases v' with ⟨b,rest⟩
        have hlim : n < 145268 := by omega
        have hm' := mark_sound hlim hc hm
        have hb : bump n (count,total) = exactAt (n+1) := hh ▸ bump_exact hlim
        cases b with
        | false =>
          have hn' : primeFlag n = false := Bool.eq_false_iff.mpr fun e =>
            Bool.false_ne_true ((hm'.2 ((primeFlag_eq hlim).1 e)))
          simp only [bump, hn', Bool.false_eq_true, if_false] at hb
          exact ih (gd.trans hb.symm) (by simpa [hm,d] using hv)
        | true =>
          have hn' := (primeFlag_eq hlim).2 (hm'.1 rfl)
          simp only [bump, hn', if_true] at hb
          exact ih (gd.trans hb.symm) (by simpa [hm,d] using hv)
    · split at hv
      next h => subst stop; simpa [hh] using hv
      · contradiction

private theorem wheelJump {n count total : ℕ} {v : ℕ × ℕ}
    (len word product inverse : ℕ) (hh : exactAt n = (count,total))
    (cop : modulus * inverse ≡ 1 [MOD product])
    (hv : wheelWalk len n (n+len) word product count total = some v)
    (hk : n+len ≤ 145268) : exactAt (n+len) = v :=
  wheel_sound hh (Nat.coprime_of_mul_modEq_one inverse cop).symm hv hk

private theorem start : exactAt 0 = (0, 0) := by simp [exactAt, primePrefixSum]

private def good (i : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ prime (i + 1) ∣ primePrefixSum k ∧ prime (i + 1) < primePrefixSum k

private theorem term {i p t k s₀ s₁ : ℕ}
    (hstart : exactAt p = (i,s₀)) (hend : exactAt t = (k,s₁))
    (hp : p.Prime) (hk : 1 ≤ k) (hd : p ∣ s₁) (hlt : p < s₁) : good i := by
  have hi : Nat.count Nat.Prime p = i := congrArg Prod.fst hstart
  have ht : Nat.count Nat.Prime t = k := congrArg Prod.fst hend
  have hs : primePrefixSum (Nat.count Nat.Prime t) = s₁ := congrArg Prod.snd hend
  have heq : prime (i+1) = p := by
    simp only [prime, Nat.add_sub_cancel, ← hi, Nat.nth_count hp]
  rw [ht] at hs
  exact ⟨k,hk,heq ▸ hs ▸ hd,heq ▸ hs ▸ hlt⟩

private theorem extend (i : ℕ) (h : ∀ j < i, good j) (v : good i) :
    ∀ j < i+1, good j := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with hji | rfl
  · exact h j hji
  · exact v


private def s2 : PLift (exactAt 2 = (0,0)) :=
  ⟨wheelJump (n:=0) 2 0 1 0 start (by decide) (by decide +kernel) (by decide)⟩

private def s3 : PLift (exactAt 3 = (1,2)) :=
  ⟨wheelJump (n:=2) 1 0 1 0 s2.down (by decide) (by decide +kernel) (by decide)⟩

private def s5 : PLift (exactAt 5 = (2,5)) :=
  ⟨wheelJump (n:=3) 2 0 1 0 s3.down (by decide) (by decide +kernel) (by decide)⟩

private def s6 : PLift (exactAt 6 = (3,10)) :=
  ⟨wheelJump (n:=5) 1 0 1 0 s5.down (by decide) (by decide +kernel) (by decide)⟩

private def s7 : PLift (exactAt 7 = (3,10)) :=
  ⟨wheelJump (n:=6) 1 0 1 0 s6.down (by decide) (by decide +kernel) (by decide)⟩

private def s11 : PLift (exactAt 11 = (4,17)) :=
  ⟨wheelJump (n:=7) 4 0 1 0 s7.down (by decide) (by decide +kernel) (by decide)⟩

private def s12 : PLift (exactAt 12 = (5,28)) :=
  ⟨wheelJump (n:=11) 1 0 1 0 s11.down (by decide) (by decide +kernel) (by decide)⟩

private def s13 : PLift (exactAt 13 = (5,28)) :=
  ⟨wheelJump (n:=12) 1 0 1 0 s12.down (by decide) (by decide +kernel) (by decide)⟩

private def s17 : PLift (exactAt 17 = (6,41)) :=
  ⟨wheelJump (n:=13) 4 0 1 0 s13.down (by decide) (by decide +kernel) (by decide)⟩

private def s18 : PLift (exactAt 18 = (7,58)) :=
  ⟨wheelJump (n:=17) 1 0 1 0 s17.down (by decide) (by decide +kernel) (by decide)⟩

private def s19 : PLift (exactAt 19 = (7,58)) :=
  ⟨wheelJump (n:=18) 1 0 1 0 s18.down (by decide) (by decide +kernel) (by decide)⟩

private def s20 : PLift (exactAt 20 = (8,77)) :=
  ⟨wheelJump (n:=19) 1 0 1 0 s19.down (by decide) (by decide +kernel) (by decide)⟩

private def s23 : PLift (exactAt 23 = (8,77)) :=
  ⟨wheelJump (n:=20) 3 0 1 0 s20.down (by decide) (by decide +kernel) (by decide)⟩

private def s29 : PLift (exactAt 29 = (9,100)) :=
  ⟨wheelJump (n:=23) 6 0 1 0 s23.down (by decide) (by decide +kernel) (by decide)⟩

private def s30 : PLift (exactAt 30 = (10,129)) :=
  ⟨wheelJump (n:=29) 1 0 1 0 s29.down (by decide) (by decide +kernel) (by decide)⟩

private def s31 : PLift (exactAt 31 = (10,129)) :=
  ⟨wheelJump (n:=30) 1 0 1 0 s30.down (by decide) (by decide +kernel) (by decide)⟩

private def s37 : PLift (exactAt 37 = (11,160)) :=
  ⟨wheelJump (n:=31) 6 0 1 0 s31.down (by decide) (by decide +kernel) (by decide)⟩

private def s41 : PLift (exactAt 41 = (12,197)) :=
  ⟨wheelJump (n:=37) 4 0 1 0 s37.down (by decide) (by decide +kernel) (by decide)⟩

private def s42 : PLift (exactAt 42 = (13,238)) :=
  ⟨wheelJump (n:=41) 1 0 1 0 s41.down (by decide) (by decide +kernel) (by decide)⟩

private def s43 : PLift (exactAt 43 = (13,238)) :=
  ⟨wheelJump (n:=42) 1 0 1 0 s42.down (by decide) (by decide +kernel) (by decide)⟩

private def s47 : PLift (exactAt 47 = (14,281)) :=
  ⟨wheelJump (n:=43) 4 0 1 0 s43.down (by decide) (by decide +kernel) (by decide)⟩

private def s48 : PLift (exactAt 48 = (15,328)) :=
  ⟨wheelJump (n:=47) 1 0 1 0 s47.down (by decide) (by decide +kernel) (by decide)⟩

private def s53 : PLift (exactAt 53 = (15,328)) :=
  ⟨wheelJump (n:=48) 5 0 1 0 s48.down (by decide) (by decide +kernel) (by decide)⟩

private def s54 : PLift (exactAt 54 = (16,381)) :=
  ⟨wheelJump (n:=53) 1 0 1 0 s53.down (by decide) (by decide +kernel) (by decide)⟩

private def s59 : PLift (exactAt 59 = (16,381)) :=
  ⟨wheelJump (n:=54) 5 0 1 0 s54.down (by decide) (by decide +kernel) (by decide)⟩

private def s61 : PLift (exactAt 61 = (17,440)) :=
  ⟨wheelJump (n:=59) 2 0 1 0 s59.down (by decide) (by decide +kernel) (by decide)⟩

private def s62 : PLift (exactAt 62 = (18,501)) :=
  ⟨wheelJump (n:=61) 1 0 1 0 s61.down (by decide) (by decide +kernel) (by decide)⟩

private def s67 : PLift (exactAt 67 = (18,501)) :=
  ⟨wheelJump (n:=62) 5 0 1 0 s62.down (by decide) (by decide +kernel) (by decide)⟩

private def s68 : PLift (exactAt 68 = (19,568)) :=
  ⟨wheelJump (n:=67) 1 0 1 0 s67.down (by decide) (by decide +kernel) (by decide)⟩

private def s71 : PLift (exactAt 71 = (19,568)) :=
  ⟨wheelJump (n:=68) 3 0 1 0 s68.down (by decide) (by decide +kernel) (by decide)⟩

private def s73 : PLift (exactAt 73 = (20,639)) :=
  ⟨wheelJump (n:=71) 2 0 1 0 s71.down (by decide) (by decide +kernel) (by decide)⟩

private def s74 : PLift (exactAt 74 = (21,712)) :=
  ⟨wheelJump (n:=73) 1 0 1 0 s73.down (by decide) (by decide +kernel) (by decide)⟩

private def s79 : PLift (exactAt 79 = (21,712)) :=
  ⟨wheelJump (n:=74) 5 0 1 0 s74.down (by decide) (by decide +kernel) (by decide)⟩

private def s80 : PLift (exactAt 80 = (22,791)) :=
  ⟨wheelJump (n:=79) 1 0 1 0 s79.down (by decide) (by decide +kernel) (by decide)⟩

private def s83 : PLift (exactAt 83 = (22,791)) :=
  ⟨wheelJump (n:=80) 3 0 1 0 s80.down (by decide) (by decide +kernel) (by decide)⟩

private def s84 : PLift (exactAt 84 = (23,874)) :=
  ⟨wheelJump (n:=83) 1 0 1 0 s83.down (by decide) (by decide +kernel) (by decide)⟩

private def s89 : PLift (exactAt 89 = (23,874)) :=
  ⟨wheelJump (n:=84) 5 0 1 0 s84.down (by decide) (by decide +kernel) (by decide)⟩

private def s90 : PLift (exactAt 90 = (24,963)) :=
  ⟨wheelJump (n:=89) 1 0 1 0 s89.down (by decide) (by decide +kernel) (by decide)⟩

private def s97 : PLift (exactAt 97 = (24,963)) :=
  ⟨wheelJump (n:=90) 7 0 1 0 s90.down (by decide) (by decide +kernel) (by decide)⟩

private def s98 : PLift (exactAt 98 = (25,1060)) :=
  ⟨wheelJump (n:=97) 1 0 1 0 s97.down (by decide) (by decide +kernel) (by decide)⟩

private def s101 : PLift (exactAt 101 = (25,1060)) :=
  ⟨wheelJump (n:=98) 3 0 1 0 s98.down (by decide) (by decide +kernel) (by decide)⟩

private def s103 : PLift (exactAt 103 = (26,1161)) :=
  ⟨wheelJump (n:=101) 2 0 1 0 s101.down (by decide) (by decide +kernel) (by decide)⟩

private def s104 : PLift (exactAt 104 = (27,1264)) :=
  ⟨wheelJump (n:=103) 1 0 1 0 s103.down (by decide) (by decide +kernel) (by decide)⟩

private def s107 : PLift (exactAt 107 = (27,1264)) :=
  ⟨wheelJump (n:=104) 3 0 1 0 s104.down (by decide) (by decide +kernel) (by decide)⟩

private def s108 : PLift (exactAt 108 = (28,1371)) :=
  ⟨wheelJump (n:=107) 1 0 1 0 s107.down (by decide) (by decide +kernel) (by decide)⟩

private def s109 : PLift (exactAt 109 = (28,1371)) :=
  ⟨wheelJump (n:=108) 1 0 1 0 s108.down (by decide) (by decide +kernel) (by decide)⟩

private def s110 : PLift (exactAt 110 = (29,1480)) :=
  ⟨wheelJump (n:=109) 1 0 1 0 s109.down (by decide) (by decide +kernel) (by decide)⟩

private def s113 : PLift (exactAt 113 = (29,1480)) :=
  ⟨wheelJump (n:=110) 3 0 1 0 s110.down (by decide) (by decide +kernel) (by decide)⟩

private def s114 : PLift (exactAt 114 = (30,1593)) :=
  ⟨wheelJump (n:=113) 1 0 1 0 s113.down (by decide) (by decide +kernel) (by decide)⟩

private def s127 : PLift (exactAt 127 = (30,1593)) :=
  ⟨wheelJump (n:=114) 13 0 1 0 s114.down (by decide) (by decide +kernel) (by decide)⟩

private def s131 : PLift (exactAt 131 = (31,1720)) :=
  ⟨wheelJump (n:=127) 4 0 1 0 s127.down (by decide) (by decide +kernel) (by decide)⟩

private def s132 : PLift (exactAt 132 = (32,1851)) :=
  ⟨wheelJump (n:=131) 1 0 1 0 s131.down (by decide) (by decide +kernel) (by decide)⟩

private def s137 : PLift (exactAt 137 = (32,1851)) :=
  ⟨wheelJump (n:=132) 5 0 1 0 s132.down (by decide) (by decide +kernel) (by decide)⟩

private def s139 : PLift (exactAt 139 = (33,1988)) :=
  ⟨wheelJump (n:=137) 2 0 1 0 s137.down (by decide) (by decide +kernel) (by decide)⟩

private def s140 : PLift (exactAt 140 = (34,2127)) :=
  ⟨wheelJump (n:=139) 1 0 1 0 s139.down (by decide) (by decide +kernel) (by decide)⟩

private def s149 : PLift (exactAt 149 = (34,2127)) :=
  ⟨wheelJump (n:=140) 9 0 1 0 s140.down (by decide) (by decide +kernel) (by decide)⟩

private def s150 : PLift (exactAt 150 = (35,2276)) :=
  ⟨wheelJump (n:=149) 1 0 1 0 s149.down (by decide) (by decide +kernel) (by decide)⟩

private def s151 : PLift (exactAt 151 = (35,2276)) :=
  ⟨wheelJump (n:=150) 1 0 1 0 s150.down (by decide) (by decide +kernel) (by decide)⟩

private def s152 : PLift (exactAt 152 = (36,2427)) :=
  ⟨wheelJump (n:=151) 1 0 1 0 s151.down (by decide) (by decide +kernel) (by decide)⟩

private def s157 : PLift (exactAt 157 = (36,2427)) :=
  ⟨wheelJump (n:=152) 5 0 1 0 s152.down (by decide) (by decide +kernel) (by decide)⟩

private def s163 : PLift (exactAt 163 = (37,2584)) :=
  ⟨wheelJump (n:=157) 6 0 1 0 s157.down (by decide) (by decide +kernel) (by decide)⟩

private def s164 : PLift (exactAt 164 = (38,2747)) :=
  ⟨wheelJump (n:=163) 1 0 1 0 s163.down (by decide) (by decide +kernel) (by decide)⟩

private def s167 : PLift (exactAt 167 = (38,2747)) :=
  ⟨wheelJump (n:=164) 3 0 1 0 s164.down (by decide) (by decide +kernel) (by decide)⟩

private def s168 : PLift (exactAt 168 = (39,2914)) :=
  ⟨wheelJump (n:=167) 1 0 1 0 s167.down (by decide) (by decide +kernel) (by decide)⟩

private def s173 : PLift (exactAt 173 = (39,2914)) :=
  ⟨wheelJump (n:=168) 5 0 1 0 s168.down (by decide) (by decide +kernel) (by decide)⟩

private def s179 : PLift (exactAt 179 = (40,3087)) :=
  ⟨wheelJump (n:=173) 6 0 1 0 s173.down (by decide) (by decide +kernel) (by decide)⟩

private def s181 : PLift (exactAt 181 = (41,3266)) :=
  ⟨wheelJump (n:=179) 2 0 1 0 s179.down (by decide) (by decide +kernel) (by decide)⟩

private def s182 : PLift (exactAt 182 = (42,3447)) :=
  ⟨wheelJump (n:=181) 1 0 1 0 s181.down (by decide) (by decide +kernel) (by decide)⟩

private def s191 : PLift (exactAt 191 = (42,3447)) :=
  ⟨wheelJump (n:=182) 9 0 1 0 s182.down (by decide) (by decide +kernel) (by decide)⟩

private def s193 : PLift (exactAt 193 = (43,3638)) :=
  ⟨wheelJump (n:=191) 2 0 1 0 s191.down (by decide) (by decide +kernel) (by decide)⟩

private def s194 : PLift (exactAt 194 = (44,3831)) :=
  ⟨wheelJump (n:=193) 1 0 1 0 s193.down (by decide) (by decide +kernel) (by decide)⟩

private def s197 : PLift (exactAt 197 = (44,3831)) :=
  ⟨wheelJump (n:=194) 3 0 1 0 s194.down (by decide) (by decide +kernel) (by decide)⟩

private def s199 : PLift (exactAt 199 = (45,4028)) :=
  ⟨wheelJump (n:=197) 2 0 1 0 s197.down (by decide) (by decide +kernel) (by decide)⟩

private def s200 : PLift (exactAt 200 = (46,4227)) :=
  ⟨wheelJump (n:=199) 1 0 1 0 s199.down (by decide) (by decide +kernel) (by decide)⟩

private def s211 : PLift (exactAt 211 = (46,4227)) :=
  ⟨wheelJump (n:=200) 11 0 1 0 s200.down (by decide) (by decide +kernel) (by decide)⟩

private def s212 : PLift (exactAt 212 = (47,4438)) :=
  ⟨wheelJump (n:=211) 1 0 1 0 s211.down (by decide) (by decide +kernel) (by decide)⟩

private def s223 : PLift (exactAt 223 = (47,4438)) :=
  ⟨wheelJump (n:=212) 11 0 1 0 s212.down (by decide) (by decide +kernel) (by decide)⟩

private def s227 : PLift (exactAt 227 = (48,4661)) :=
  ⟨wheelJump (n:=223) 4 0 1 0 s223.down (by decide) (by decide +kernel) (by decide)⟩

private def s228 : PLift (exactAt 228 = (49,4888)) :=
  ⟨wheelJump (n:=227) 1 0 1 0 s227.down (by decide) (by decide +kernel) (by decide)⟩

private def s229 : PLift (exactAt 229 = (49,4888)) :=
  ⟨wheelJump (n:=228) 1 0 1 0 s228.down (by decide) (by decide +kernel) (by decide)⟩

private def s233 : PLift (exactAt 233 = (50,5117)) :=
  ⟨wheelJump (n:=229) 4 0 1 0 s229.down (by decide) (by decide +kernel) (by decide)⟩

private def s239 : PLift (exactAt 239 = (51,5350)) :=
  ⟨wheelJump (n:=233) 6 0 1 0 s233.down (by decide) (by decide +kernel) (by decide)⟩

private def s241 : PLift (exactAt 241 = (52,5589)) :=
  ⟨wheelJump (n:=239) 2 0 1 0 s239.down (by decide) (by decide +kernel) (by decide)⟩

private def s251 : PLift (exactAt 251 = (53,5830)) :=
  ⟨wheelJump (n:=241) 10 0 1 0 s241.down (by decide) (by decide +kernel) (by decide)⟩

private def s252 : PLift (exactAt 252 = (54,6081)) :=
  ⟨wheelJump (n:=251) 1 0 1 0 s251.down (by decide) (by decide +kernel) (by decide)⟩

private def s257 : PLift (exactAt 257 = (54,6081)) :=
  ⟨wheelJump (n:=252) 5 0 1 0 s252.down (by decide) (by decide +kernel) (by decide)⟩

private def s258 : PLift (exactAt 258 = (55,6338)) :=
  ⟨wheelJump (n:=257) 1 0 1 0 s257.down (by decide) (by decide +kernel) (by decide)⟩

private def s263 : PLift (exactAt 263 = (55,6338)) :=
  ⟨wheelJump (n:=258) 5 0 1 0 s258.down (by decide) (by decide +kernel) (by decide)⟩

private def s269 : PLift (exactAt 269 = (56,6601)) :=
  ⟨wheelJump (n:=263) 6 0 1 0 s263.down (by decide) (by decide +kernel) (by decide)⟩

private def s270 : PLift (exactAt 270 = (57,6870)) :=
  ⟨wheelJump (n:=269) 1 0 1 0 s269.down (by decide) (by decide +kernel) (by decide)⟩

private def s271 : PLift (exactAt 271 = (57,6870)) :=
  ⟨wheelJump (n:=270) 1 0 1 0 s270.down (by decide) (by decide +kernel) (by decide)⟩

private def s272 : PLift (exactAt 272 = (58,7141)) :=
  ⟨wheelJump (n:=271) 1 0 1 0 s271.down (by decide) (by decide +kernel) (by decide)⟩

private def s277 : PLift (exactAt 277 = (58,7141)) :=
  ⟨wheelJump (n:=272) 5 0 1 0 s272.down (by decide) (by decide +kernel) (by decide)⟩

private def s281 : PLift (exactAt 281 = (59,7418)) :=
  ⟨wheelJump (n:=277) 4 0 1 0 s277.down (by decide) (by decide +kernel) (by decide)⟩

private def s283 : PLift (exactAt 283 = (60,7699)) :=
  ⟨wheelJump (n:=281) 2 0 1 0 s281.down (by decide) (by decide +kernel) (by decide)⟩

private def s284 : PLift (exactAt 284 = (61,7982)) :=
  ⟨wheelJump (n:=283) 1 0 1 0 s283.down (by decide) (by decide +kernel) (by decide)⟩

private def s293 : PLift (exactAt 293 = (61,7982)) :=
  ⟨wheelJump (n:=284) 9 0 1 0 s284.down (by decide) (by decide +kernel) (by decide)⟩

private def s294 : PLift (exactAt 294 = (62,8275)) :=
  ⟨wheelJump (n:=293) 1 0 1 0 s293.down (by decide) (by decide +kernel) (by decide)⟩

private def s307 : PLift (exactAt 307 = (62,8275)) :=
  ⟨wheelJump (n:=294) 13 0 1 0 s294.down (by decide) (by decide +kernel) (by decide)⟩

private def s308 : PLift (exactAt 308 = (63,8582)) :=
  ⟨wheelJump (n:=307) 1 0 1 0 s307.down (by decide) (by decide +kernel) (by decide)⟩

private def s311 : PLift (exactAt 311 = (63,8582)) :=
  ⟨wheelJump (n:=308) 3 0 1 0 s308.down (by decide) (by decide +kernel) (by decide)⟩

private def s313 : PLift (exactAt 313 = (64,8893)) :=
  ⟨wheelJump (n:=311) 2 0 1 0 s311.down (by decide) (by decide +kernel) (by decide)⟩

private def s317 : PLift (exactAt 317 = (65,9206)) :=
  ⟨wheelJump (n:=313) 4 0 1 0 s313.down (by decide) (by decide +kernel) (by decide)⟩

private def s331 : PLift (exactAt 331 = (66,9523)) :=
  ⟨wheelJump (n:=317) 14 0 1 0 s317.down (by decide) (by decide +kernel) (by decide)⟩

private def s332 : PLift (exactAt 332 = (67,9854)) :=
  ⟨wheelJump (n:=331) 1 0 1 0 s331.down (by decide) (by decide +kernel) (by decide)⟩

private def s337 : PLift (exactAt 337 = (67,9854)) :=
  ⟨wheelJump (n:=332) 5 0 1 0 s332.down (by decide) (by decide +kernel) (by decide)⟩

private def s347 : PLift (exactAt 347 = (68,10191)) :=
  ⟨wheelJump (n:=337) 10 0 1 0 s337.down (by decide) (by decide +kernel) (by decide)⟩

private def s348 : PLift (exactAt 348 = (69,10538)) :=
  ⟨wheelJump (n:=347) 1 0 1 0 s347.down (by decide) (by decide +kernel) (by decide)⟩

private def s349 : PLift (exactAt 349 = (69,10538)) :=
  ⟨wheelJump (n:=348) 1 0 1 0 s348.down (by decide) (by decide +kernel) (by decide)⟩

private def s350 : PLift (exactAt 350 = (70,10887)) :=
  ⟨wheelJump (n:=349) 1 0 1 0 s349.down (by decide) (by decide +kernel) (by decide)⟩

private def s353 : PLift (exactAt 353 = (70,10887)) :=
  ⟨wheelJump (n:=350) 3 0 1 0 s350.down (by decide) (by decide +kernel) (by decide)⟩

private def s354 : PLift (exactAt 354 = (71,11240)) :=
  ⟨wheelJump (n:=353) 1 0 1 0 s353.down (by decide) (by decide +kernel) (by decide)⟩

private def s359 : PLift (exactAt 359 = (71,11240)) :=
  ⟨wheelJump (n:=354) 5 0 1 0 s354.down (by decide) (by decide +kernel) (by decide)⟩

private def s360 : PLift (exactAt 360 = (72,11599)) :=
  ⟨wheelJump (n:=359) 1 0 1 0 s359.down (by decide) (by decide +kernel) (by decide)⟩

private def s367 : PLift (exactAt 367 = (72,11599)) :=
  ⟨wheelJump (n:=360) 7 0 1 0 s360.down (by decide) (by decide +kernel) (by decide)⟩

private def s373 : PLift (exactAt 373 = (73,11966)) :=
  ⟨wheelJump (n:=367) 6 0 1 0 s367.down (by decide) (by decide +kernel) (by decide)⟩

private def s379 : PLift (exactAt 379 = (74,12339)) :=
  ⟨wheelJump (n:=373) 6 0 1 0 s373.down (by decide) (by decide +kernel) (by decide)⟩

private def s382 : PLift (exactAt 382 = (75,12718)) :=
  ⟨wheelJump (n:=379) 3 0 1 0 s379.down (by decide) (by decide +kernel) (by decide)⟩

private def s383 : PLift (exactAt 383 = (75,12718)) :=
  ⟨wheelJump (n:=382) 1 0 1 0 s382.down (by decide) (by decide +kernel) (by decide)⟩

private def s384 : PLift (exactAt 384 = (76,13101)) :=
  ⟨wheelJump (n:=383) 1 0 383 379 s383.down (by decide) (by decide +kernel) (by decide)⟩

private def s389 : PLift (exactAt 389 = (76,13101)) :=
  ⟨wheelJump (n:=384) 5 0 1 0 s384.down (by decide) (by decide +kernel) (by decide)⟩

private def s397 : PLift (exactAt 397 = (77,13490)) :=
  ⟨wheelJump (n:=389) 8 2048 389 340 s389.down (by decide) (by decide +kernel) (by decide)⟩

private def s398 : PLift (exactAt 398 = (78,13887)) :=
  ⟨wheelJump (n:=397) 1 0 397 98 s397.down (by decide) (by decide +kernel) (by decide)⟩

private def s401 : PLift (exactAt 401 = (78,13887)) :=
  ⟨wheelJump (n:=398) 3 0 1 0 s398.down (by decide) (by decide +kernel) (by decide)⟩

private def s409 : PLift (exactAt 409 = (79,14288)) :=
  ⟨wheelJump (n:=401) 8 329216 401 128 s401.down (by decide) (by decide +kernel) (by decide)⟩

private def s419 : PLift (exactAt 419 = (80,14697)) :=
  ⟨wheelJump (n:=409) 10 0 409 74 s409.down (by decide) (by decide +kernel) (by decide)⟩

private def s421 : PLift (exactAt 421 = (81,15116)) :=
  ⟨wheelJump (n:=419) 2 0 419 345 s419.down (by decide) (by decide +kernel) (by decide)⟩

private def s431 : PLift (exactAt 431 = (82,15537)) :=
  ⟨wheelJump (n:=421) 10 0 421 126 s421.down (by decide) (by decide +kernel) (by decide)⟩

private def s432 : PLift (exactAt 432 = (83,15968)) :=
  ⟨wheelJump (n:=431) 1 0 431 340 s431.down (by decide) (by decide +kernel) (by decide)⟩

private def s433 : PLift (exactAt 433 = (83,15968)) :=
  ⟨wheelJump (n:=432) 1 0 1 0 s432.down (by decide) (by decide +kernel) (by decide)⟩

private def s439 : PLift (exactAt 439 = (84,16401)) :=
  ⟨wheelJump (n:=433) 6 2304 433 16 s433.down (by decide) (by decide +kernel) (by decide)⟩

private def s440 : PLift (exactAt 440 = (85,16840)) :=
  ⟨wheelJump (n:=439) 1 0 439 379 s439.down (by decide) (by decide +kernel) (by decide)⟩

private def s443 : PLift (exactAt 443 = (85,16840)) :=
  ⟨wheelJump (n:=440) 3 0 1 0 s440.down (by decide) (by decide +kernel) (by decide)⟩

private def s444 : PLift (exactAt 444 = (86,17283)) :=
  ⟨wheelJump (n:=443) 1 0 443 86 s443.down (by decide) (by decide +kernel) (by decide)⟩

private def s449 : PLift (exactAt 449 = (86,17283)) :=
  ⟨wheelJump (n:=444) 5 0 1 0 s444.down (by decide) (by decide +kernel) (by decide)⟩

private def s457 : PLift (exactAt 457 = (87,17732)) :=
  ⟨wheelJump (n:=449) 8 1280 449 178 s449.down (by decide) (by decide +kernel) (by decide)⟩

private def s461 : PLift (exactAt 461 = (88,18189)) :=
  ⟨wheelJump (n:=457) 4 0 457 272 s457.down (by decide) (by decide +kernel) (by decide)⟩

private def s462 : PLift (exactAt 462 = (89,18650)) :=
  ⟨wheelJump (n:=461) 1 0 461 167 s461.down (by decide) (by decide +kernel) (by decide)⟩

private def s463 : PLift (exactAt 463 = (89,18650)) :=
  ⟨wheelJump (n:=462) 1 0 1 0 s462.down (by decide) (by decide +kernel) (by decide)⟩

private def s464 : PLift (exactAt 464 = (90,19113)) :=
  ⟨wheelJump (n:=463) 1 0 463 439 s463.down (by decide) (by decide +kernel) (by decide)⟩

private def s467 : PLift (exactAt 467 = (90,19113)) :=
  ⟨wheelJump (n:=464) 3 0 1 0 s464.down (by decide) (by decide +kernel) (by decide)⟩

private def s479 : PLift (exactAt 479 = (91,19580)) :=
  ⟨wheelJump (n:=467) 12 1280 467 37 s467.down (by decide) (by decide +kernel) (by decide)⟩

private def s487 : PLift (exactAt 487 = (92,20059)) :=
  ⟨wheelJump (n:=479) 8 1536 479 233 s479.down (by decide) (by decide +kernel) (by decide)⟩

private def s491 : PLift (exactAt 491 = (93,20546)) :=
  ⟨wheelJump (n:=487) 4 0 487 202 s487.down (by decide) (by decide +kernel) (by decide)⟩

private def s492 : PLift (exactAt 492 = (94,21037)) :=
  ⟨wheelJump (n:=491) 1 0 491 212 s491.down (by decide) (by decide +kernel) (by decide)⟩

private def s499 : PLift (exactAt 499 = (94,21037)) :=
  ⟨wheelJump (n:=492) 7 8 1 0 s492.down (by decide) (by decide +kernel) (by decide)⟩

private def s500 : PLift (exactAt 500 = (95,21536)) :=
  ⟨wheelJump (n:=499) 1 0 499 313 s499.down (by decide) (by decide +kernel) (by decide)⟩

private def s503 : PLift (exactAt 503 = (95,21536)) :=
  ⟨wheelJump (n:=500) 3 0 1 0 s500.down (by decide) (by decide +kernel) (by decide)⟩

private def s509 : PLift (exactAt 509 = (96,22039)) :=
  ⟨wheelJump (n:=503) 6 0 503 262 s503.down (by decide) (by decide +kernel) (by decide)⟩

private def s510 : PLift (exactAt 510 = (97,22548)) :=
  ⟨wheelJump (n:=509) 1 0 509 400 s509.down (by decide) (by decide +kernel) (by decide)⟩

private def s521 : PLift (exactAt 521 = (97,22548)) :=
  ⟨wheelJump (n:=510) 11 5 1 0 s510.down (by decide) (by decide +kernel) (by decide)⟩

private def s523 : PLift (exactAt 523 = (98,23069)) :=
  ⟨wheelJump (n:=521) 2 0 521 314 s521.down (by decide) (by decide +kernel) (by decide)⟩

private def s524 : PLift (exactAt 524 = (99,23592)) :=
  ⟨wheelJump (n:=523) 1 0 523 108 s523.down (by decide) (by decide +kernel) (by decide)⟩

private def s541 : PLift (exactAt 541 = (99,23592)) :=
  ⟨wheelJump (n:=524) 17 396040 1 0 s524.down (by decide) (by decide +kernel) (by decide)⟩

private def s547 : PLift (exactAt 547 = (100,24133)) :=
  ⟨wheelJump (n:=541) 6 0 541 447 s541.down (by decide) (by decide +kernel) (by decide)⟩

private def s557 : PLift (exactAt 557 = (101,24680)) :=
  ⟨wheelJump (n:=547) 10 2304 547 472 s547.down (by decide) (by decide +kernel) (by decide)⟩

private def s563 : PLift (exactAt 563 = (102,25237)) :=
  ⟨wheelJump (n:=557) 6 1536 557 396 s557.down (by decide) (by decide +kernel) (by decide)⟩

private def s569 : PLift (exactAt 569 = (103,25800)) :=
  ⟨wheelJump (n:=563) 6 0 563 429 s563.down (by decide) (by decide +kernel) (by decide)⟩

private def s571 : PLift (exactAt 571 = (104,26369)) :=
  ⟨wheelJump (n:=569) 2 0 569 20 s569.down (by decide) (by decide +kernel) (by decide)⟩

private def s572 : PLift (exactAt 572 = (105,26940)) :=
  ⟨wheelJump (n:=571) 1 0 571 315 s571.down (by decide) (by decide +kernel) (by decide)⟩

private def s577 : PLift (exactAt 577 = (105,26940)) :=
  ⟨wheelJump (n:=572) 5 0 1 0 s572.down (by decide) (by decide +kernel) (by decide)⟩

private def s587 : PLift (exactAt 587 = (106,27517)) :=
  ⟨wheelJump (n:=577) 10 1280 577 108 s577.down (by decide) (by decide +kernel) (by decide)⟩

private def s588 : PLift (exactAt 588 = (107,28104)) :=
  ⟨wheelJump (n:=587) 1 0 587 415 s587.down (by decide) (by decide +kernel) (by decide)⟩

private def s593 : PLift (exactAt 593 = (107,28104)) :=
  ⟨wheelJump (n:=588) 5 9 1 0 s588.down (by decide) (by decide +kernel) (by decide)⟩

private def s599 : PLift (exactAt 599 = (108,28697)) :=
  ⟨wheelJump (n:=593) 6 0 593 124 s593.down (by decide) (by decide +kernel) (by decide)⟩

private def s600 : PLift (exactAt 600 = (109,29296)) :=
  ⟨wheelJump (n:=599) 1 0 599 183 s599.down (by decide) (by decide +kernel) (by decide)⟩

private def s601 : PLift (exactAt 601 = (109,29296)) :=
  ⟨wheelJump (n:=600) 1 0 1 0 s600.down (by decide) (by decide +kernel) (by decide)⟩

private def s607 : PLift (exactAt 607 = (110,29897)) :=
  ⟨wheelJump (n:=601) 6 0 601 69 s601.down (by decide) (by decide +kernel) (by decide)⟩

private def s613 : PLift (exactAt 613 = (111,30504)) :=
  ⟨wheelJump (n:=607) 6 1536 607 465 s607.down (by decide) (by decide +kernel) (by decide)⟩

private def s617 : PLift (exactAt 617 = (112,31117)) :=
  ⟨wheelJump (n:=613) 4 0 613 138 s613.down (by decide) (by decide +kernel) (by decide)⟩

private def s619 : PLift (exactAt 619 = (113,31734)) :=
  ⟨wheelJump (n:=617) 2 0 617 28 s617.down (by decide) (by decide +kernel) (by decide)⟩

private def s631 : PLift (exactAt 631 = (114,32353)) :=
  ⟨wheelJump (n:=619) 12 2048 619 279 s619.down (by decide) (by decide +kernel) (by decide)⟩

private def s641 : PLift (exactAt 641 = (115,32984)) :=
  ⟨wheelJump (n:=631) 10 0 631 298 s631.down (by decide) (by decide +kernel) (by decide)⟩

private def s642 : PLift (exactAt 642 = (116,33625)) :=
  ⟨wheelJump (n:=641) 1 0 641 607 s641.down (by decide) (by decide +kernel) (by decide)⟩

private def s643 : PLift (exactAt 643 = (116,33625)) :=
  ⟨wheelJump (n:=642) 1 0 1 0 s642.down (by decide) (by decide +kernel) (by decide)⟩

private def s644 : PLift (exactAt 644 = (117,34268)) :=
  ⟨wheelJump (n:=643) 1 0 643 20 s643.down (by decide) (by decide +kernel) (by decide)⟩

private def s647 : PLift (exactAt 647 = (117,34268)) :=
  ⟨wheelJump (n:=644) 3 0 1 0 s644.down (by decide) (by decide +kernel) (by decide)⟩

private def s653 : PLift (exactAt 653 = (118,34915)) :=
  ⟨wheelJump (n:=647) 6 1280 647 442 s647.down (by decide) (by decide +kernel) (by decide)⟩

private def s659 : PLift (exactAt 659 = (119,35568)) :=
  ⟨wheelJump (n:=653) 6 0 653 300 s653.down (by decide) (by decide +kernel) (by decide)⟩

private def s660 : PLift (exactAt 660 = (120,36227)) :=
  ⟨wheelJump (n:=659) 1 0 659 610 s659.down (by decide) (by decide +kernel) (by decide)⟩

private def s661 : PLift (exactAt 661 = (120,36227)) :=
  ⟨wheelJump (n:=660) 1 0 1 0 s660.down (by decide) (by decide +kernel) (by decide)⟩

private def s673 : PLift (exactAt 673 = (121,36888)) :=
  ⟨wheelJump (n:=661) 12 330496 661 562 s661.down (by decide) (by decide +kernel) (by decide)⟩

private def s677 : PLift (exactAt 677 = (122,37561)) :=
  ⟨wheelJump (n:=673) 4 0 673 340 s673.down (by decide) (by decide +kernel) (by decide)⟩

private def s683 : PLift (exactAt 683 = (123,38238)) :=
  ⟨wheelJump (n:=677) 6 0 677 419 s677.down (by decide) (by decide +kernel) (by decide)⟩

private def s691 : PLift (exactAt 691 = (124,38921)) :=
  ⟨wheelJump (n:=683) 8 1536 683 559 s683.down (by decide) (by decide +kernel) (by decide)⟩

private def s692 : PLift (exactAt 692 = (125,39612)) :=
  ⟨wheelJump (n:=691) 1 0 691 588 s691.down (by decide) (by decide +kernel) (by decide)⟩

private def s701 : PLift (exactAt 701 = (125,39612)) :=
  ⟨wheelJump (n:=692) 9 8 1 0 s692.down (by decide) (by decide +kernel) (by decide)⟩

private def s702 : PLift (exactAt 702 = (126,40313)) :=
  ⟨wheelJump (n:=701) 1 0 701 674 s701.down (by decide) (by decide +kernel) (by decide)⟩

private def s709 : PLift (exactAt 709 = (126,40313)) :=
  ⟨wheelJump (n:=702) 7 9 1 0 s702.down (by decide) (by decide +kernel) (by decide)⟩

private def s719 : PLift (exactAt 719 = (127,41022)) :=
  ⟨wheelJump (n:=709) 10 2816 709 238 s709.down (by decide) (by decide +kernel) (by decide)⟩

private def s727 : PLift (exactAt 727 = (128,41741)) :=
  ⟨wheelJump (n:=719) 8 0 719 388 s719.down (by decide) (by decide +kernel) (by decide)⟩

private def s728 : PLift (exactAt 728 = (129,42468)) :=
  ⟨wheelJump (n:=727) 1 0 727 621 s727.down (by decide) (by decide +kernel) (by decide)⟩

private def s733 : PLift (exactAt 733 = (129,42468)) :=
  ⟨wheelJump (n:=728) 5 8 1 0 s728.down (by decide) (by decide +kernel) (by decide)⟩

private def s739 : PLift (exactAt 739 = (130,43201)) :=
  ⟨wheelJump (n:=733) 6 1280 733 464 s733.down (by decide) (by decide +kernel) (by decide)⟩

private def s743 : PLift (exactAt 743 = (131,43940)) :=
  ⟨wheelJump (n:=739) 4 0 739 48 s739.down (by decide) (by decide +kernel) (by decide)⟩

private def s751 : PLift (exactAt 751 = (132,44683)) :=
  ⟨wheelJump (n:=743) 8 0 743 677 s743.down (by decide) (by decide +kernel) (by decide)⟩

private def s757 : PLift (exactAt 757 = (133,45434)) :=
  ⟨wheelJump (n:=751) 6 0 751 140 s751.down (by decide) (by decide +kernel) (by decide)⟩

private def s758 : PLift (exactAt 758 = (134,46191)) :=
  ⟨wheelJump (n:=757) 1 0 757 475 s757.down (by decide) (by decide +kernel) (by decide)⟩

private def s761 : PLift (exactAt 761 = (134,46191)) :=
  ⟨wheelJump (n:=758) 3 0 1 0 s758.down (by decide) (by decide +kernel) (by decide)⟩

private def s764 : PLift (exactAt 764 = (135,46952)) :=
  ⟨wheelJump (n:=761) 3 0 761 589 s761.down (by decide) (by decide +kernel) (by decide)⟩

private def s769 : PLift (exactAt 769 = (135,46952)) :=
  ⟨wheelJump (n:=764) 5 6 1 0 s764.down (by decide) (by decide +kernel) (by decide)⟩

private def s773 : PLift (exactAt 773 = (136,47721)) :=
  ⟨wheelJump (n:=769) 4 0 769 151 s769.down (by decide) (by decide +kernel) (by decide)⟩

private def s787 : PLift (exactAt 787 = (137,48494)) :=
  ⟨wheelJump (n:=773) 14 329984 773 735 s773.down (by decide) (by decide +kernel) (by decide)⟩

private def s797 : PLift (exactAt 797 = (138,49281)) :=
  ⟨wheelJump (n:=787) 10 1536 787 738 s787.down (by decide) (by decide +kernel) (by decide)⟩

private def s798 : PLift (exactAt 798 = (139,50078)) :=
  ⟨wheelJump (n:=797) 1 0 797 761 s797.down (by decide) (by decide +kernel) (by decide)⟩

private def s809 : PLift (exactAt 809 = (139,50078)) :=
  ⟨wheelJump (n:=798) 11 1288 1 0 s798.down (by decide) (by decide +kernel) (by decide)⟩

private def s810 : PLift (exactAt 810 = (140,50887)) :=
  ⟨wheelJump (n:=809) 1 0 809 553 s809.down (by decide) (by decide +kernel) (by decide)⟩

private def s811 : PLift (exactAt 811 = (140,50887)) :=
  ⟨wheelJump (n:=810) 1 0 1 0 s810.down (by decide) (by decide +kernel) (by decide)⟩

private def s821 : PLift (exactAt 821 = (141,51698)) :=
  ⟨wheelJump (n:=811) 10 2304 811 231 s811.down (by decide) (by decide +kernel) (by decide)⟩

private def s822 : PLift (exactAt 822 = (142,52519)) :=
  ⟨wheelJump (n:=821) 1 0 821 481 s821.down (by decide) (by decide +kernel) (by decide)⟩

private def s823 : PLift (exactAt 823 = (142,52519)) :=
  ⟨wheelJump (n:=822) 1 0 1 0 s822.down (by decide) (by decide +kernel) (by decide)⟩

private def s824 : PLift (exactAt 824 = (143,53342)) :=
  ⟨wheelJump (n:=823) 1 0 823 393 s823.down (by decide) (by decide +kernel) (by decide)⟩

private def s827 : PLift (exactAt 827 = (143,53342)) :=
  ⟨wheelJump (n:=824) 3 0 1 0 s824.down (by decide) (by decide +kernel) (by decide)⟩

private def s828 : PLift (exactAt 828 = (144,54169)) :=
  ⟨wheelJump (n:=827) 1 0 827 731 s827.down (by decide) (by decide +kernel) (by decide)⟩

private def s829 : PLift (exactAt 829 = (144,54169)) :=
  ⟨wheelJump (n:=828) 1 0 1 0 s828.down (by decide) (by decide +kernel) (by decide)⟩

private def s830 : PLift (exactAt 830 = (145,54998)) :=
  ⟨wheelJump (n:=829) 1 0 829 221 s829.down (by decide) (by decide +kernel) (by decide)⟩

private def s839 : PLift (exactAt 839 = (145,54998)) :=
  ⟨wheelJump (n:=830) 9 0 1 0 s830.down (by decide) (by decide +kernel) (by decide)⟩

private def s853 : PLift (exactAt 853 = (146,55837)) :=
  ⟨wheelJump (n:=839) 14 724480 839 260 s839.down (by decide) (by decide +kernel) (by decide)⟩

private def s857 : PLift (exactAt 857 = (147,56690)) :=
  ⟨wheelJump (n:=853) 4 0 853 121 s853.down (by decide) (by decide +kernel) (by decide)⟩

private def s859 : PLift (exactAt 859 = (148,57547)) :=
  ⟨wheelJump (n:=857) 2 0 857 385 s857.down (by decide) (by decide +kernel) (by decide)⟩

private def s863 : PLift (exactAt 863 = (149,58406)) :=
  ⟨wheelJump (n:=859) 4 0 859 418 s859.down (by decide) (by decide +kernel) (by decide)⟩

private def s877 : PLift (exactAt 877 = (150,59269)) :=
  ⟨wheelJump (n:=863) 14 394496 863 792 s863.down (by decide) (by decide +kernel) (by decide)⟩

private def s878 : PLift (exactAt 878 = (151,60146)) :=
  ⟨wheelJump (n:=877) 1 0 877 509 s877.down (by decide) (by decide +kernel) (by decide)⟩

private def s881 : PLift (exactAt 881 = (151,60146)) :=
  ⟨wheelJump (n:=878) 3 0 1 0 s878.down (by decide) (by decide +kernel) (by decide)⟩

private def s883 : PLift (exactAt 883 = (152,61027)) :=
  ⟨wheelJump (n:=881) 2 0 881 303 s881.down (by decide) (by decide +kernel) (by decide)⟩

private def s887 : PLift (exactAt 887 = (153,61910)) :=
  ⟨wheelJump (n:=883) 4 0 883 772 s883.down (by decide) (by decide +kernel) (by decide)⟩

private def s907 : PLift (exactAt 907 = (154,62797)) :=
  ⟨wheelJump (n:=887) 20 135137536 887 237 s887.down (by decide) (by decide +kernel) (by decide)⟩

private def s911 : PLift (exactAt 911 = (155,63704)) :=
  ⟨wheelJump (n:=907) 4 0 907 375 s907.down (by decide) (by decide +kernel) (by decide)⟩

private def s919 : PLift (exactAt 919 = (156,64615)) :=
  ⟨wheelJump (n:=911) 8 1280 911 309 s911.down (by decide) (by decide +kernel) (by decide)⟩

private def s929 : PLift (exactAt 929 = (157,65534)) :=
  ⟨wheelJump (n:=919) 10 1536 919 165 s919.down (by decide) (by decide +kernel) (by decide)⟩

private def s937 : PLift (exactAt 937 = (158,66463)) :=
  ⟨wheelJump (n:=929) 8 0 929 688 s929.down (by decide) (by decide +kernel) (by decide)⟩

private def s941 : PLift (exactAt 941 = (159,67400)) :=
  ⟨wheelJump (n:=937) 4 0 937 163 s937.down (by decide) (by decide +kernel) (by decide)⟩

private def s942 : PLift (exactAt 942 = (160,68341)) :=
  ⟨wheelJump (n:=941) 1 0 941 599 s941.down (by decide) (by decide +kernel) (by decide)⟩

private def s947 : PLift (exactAt 947 = (160,68341)) :=
  ⟨wheelJump (n:=942) 5 11 1 0 s942.down (by decide) (by decide +kernel) (by decide)⟩

private def s948 : PLift (exactAt 948 = (161,69288)) :=
  ⟨wheelJump (n:=947) 1 0 947 691 s947.down (by decide) (by decide +kernel) (by decide)⟩

private def s953 : PLift (exactAt 953 = (161,69288)) :=
  ⟨wheelJump (n:=948) 5 6 1 0 s948.down (by decide) (by decide +kernel) (by decide)⟩

private def s967 : PLift (exactAt 967 = (162,70241)) :=
  ⟨wheelJump (n:=953) 14 3840 953 416 s953.down (by decide) (by decide +kernel) (by decide)⟩

private def s971 : PLift (exactAt 971 = (163,71208)) :=
  ⟨wheelJump (n:=967) 4 0 967 759 s967.down (by decide) (by decide +kernel) (by decide)⟩

private def s972 : PLift (exactAt 972 = (164,72179)) :=
  ⟨wheelJump (n:=971) 1 0 971 723 s971.down (by decide) (by decide +kernel) (by decide)⟩

private def s977 : PLift (exactAt 977 = (164,72179)) :=
  ⟨wheelJump (n:=972) 5 0 1 0 s972.down (by decide) (by decide +kernel) (by decide)⟩

private def s983 : PLift (exactAt 983 = (165,73156)) :=
  ⟨wheelJump (n:=977) 6 1280 977 37 s977.down (by decide) (by decide +kernel) (by decide)⟩

private def s984 : PLift (exactAt 984 = (166,74139)) :=
  ⟨wheelJump (n:=983) 1 0 983 837 s983.down (by decide) (by decide +kernel) (by decide)⟩

private def s991 : PLift (exactAt 991 = (166,74139)) :=
  ⟨wheelJump (n:=984) 7 11 1 0 s984.down (by decide) (by decide +kernel) (by decide)⟩

private def s992 : PLift (exactAt 992 = (167,75130)) :=
  ⟨wheelJump (n:=991) 1 0 991 816 s991.down (by decide) (by decide +kernel) (by decide)⟩

private def s997 : PLift (exactAt 997 = (167,75130)) :=
  ⟨wheelJump (n:=992) 5 0 1 0 s992.down (by decide) (by decide +kernel) (by decide)⟩

private def s998 : PLift (exactAt 998 = (168,76127)) :=
  ⟨wheelJump (n:=997) 1 0 997 660 s997.down (by decide) (by decide +kernel) (by decide)⟩

private def s1009 : PLift (exactAt 1009 = (168,76127)) :=
  ⟨wheelJump (n:=998) 11 2312 1 0 s998.down (by decide) (by decide +kernel) (by decide)⟩

private def s1010 : PLift (exactAt 1010 = (169,77136)) :=
  ⟨wheelJump (n:=1009) 1 0 1009 780 s1009.down (by decide) (by decide +kernel) (by decide)⟩

private def s1013 : PLift (exactAt 1013 = (169,77136)) :=
  ⟨wheelJump (n:=1010) 3 0 1 0 s1010.down (by decide) (by decide +kernel) (by decide)⟩

private def s1019 : PLift (exactAt 1019 = (170,78149)) :=
  ⟨wheelJump (n:=1013) 6 0 1013 119 s1013.down (by decide) (by decide +kernel) (by decide)⟩

private def s1020 : PLift (exactAt 1020 = (171,79168)) :=
  ⟨wheelJump (n:=1019) 1 0 1019 277 s1019.down (by decide) (by decide +kernel) (by decide)⟩

private def s1021 : PLift (exactAt 1021 = (171,79168)) :=
  ⟨wheelJump (n:=1020) 1 0 1 0 s1020.down (by decide) (by decide +kernel) (by decide)⟩

private def s1031 : PLift (exactAt 1031 = (172,80189)) :=
  ⟨wheelJump (n:=1021) 10 1536 1021 432 s1021.down (by decide) (by decide +kernel) (by decide)⟩

private def s1032 : PLift (exactAt 1032 = (173,81220)) :=
  ⟨wheelJump (n:=1031) 1 0 1031 159 s1031.down (by decide) (by decide +kernel) (by decide)⟩

private def s1033 : PLift (exactAt 1033 = (173,81220)) :=
  ⟨wheelJump (n:=1032) 1 0 1 0 s1032.down (by decide) (by decide +kernel) (by decide)⟩

private def s1034 : PLift (exactAt 1034 = (174,82253)) :=
  ⟨wheelJump (n:=1033) 1 0 1033 1025 s1033.down (by decide) (by decide +kernel) (by decide)⟩

private def s1039 : PLift (exactAt 1039 = (174,82253)) :=
  ⟨wheelJump (n:=1034) 5 8 1 0 s1034.down (by decide) (by decide +kernel) (by decide)⟩

private def s1040 : PLift (exactAt 1040 = (175,83292)) :=
  ⟨wheelJump (n:=1039) 1 0 1039 390 s1039.down (by decide) (by decide +kernel) (by decide)⟩

private def s1049 : PLift (exactAt 1049 = (175,83292)) :=
  ⟨wheelJump (n:=1040) 9 0 1 0 s1040.down (by decide) (by decide +kernel) (by decide)⟩

private def s1051 : PLift (exactAt 1051 = (176,84341)) :=
  ⟨wheelJump (n:=1049) 2 0 1049 38 s1049.down (by decide) (by decide +kernel) (by decide)⟩

private def s1052 : PLift (exactAt 1052 = (177,85392)) :=
  ⟨wheelJump (n:=1051) 1 0 1051 240 s1051.down (by decide) (by decide +kernel) (by decide)⟩

private def s1061 : PLift (exactAt 1061 = (177,85392)) :=
  ⟨wheelJump (n:=1052) 9 0 1 0 s1052.down (by decide) (by decide +kernel) (by decide)⟩

private def s1063 : PLift (exactAt 1063 = (178,86453)) :=
  ⟨wheelJump (n:=1061) 2 0 1061 992 s1061.down (by decide) (by decide +kernel) (by decide)⟩

private def s1069 : PLift (exactAt 1069 = (179,87516)) :=
  ⟨wheelJump (n:=1063) 6 1280 1063 636 s1063.down (by decide) (by decide +kernel) (by decide)⟩

private def s1070 : PLift (exactAt 1070 = (180,88585)) :=
  ⟨wheelJump (n:=1069) 1 0 1069 741 s1069.down (by decide) (by decide +kernel) (by decide)⟩

private def s1087 : PLift (exactAt 1087 = (180,88585)) :=
  ⟨wheelJump (n:=1070) 17 722446 1 0 s1070.down (by decide) (by decide +kernel) (by decide)⟩

private def s1088 : PLift (exactAt 1088 = (181,89672)) :=
  ⟨wheelJump (n:=1087) 1 0 1087 795 s1087.down (by decide) (by decide +kernel) (by decide)⟩

private def s1091 : PLift (exactAt 1091 = (181,89672)) :=
  ⟨wheelJump (n:=1088) 3 0 1 0 s1088.down (by decide) (by decide +kernel) (by decide)⟩

private def s1093 : PLift (exactAt 1093 = (182,90763)) :=
  ⟨wheelJump (n:=1091) 2 0 1091 686 s1091.down (by decide) (by decide +kernel) (by decide)⟩

private def s1097 : PLift (exactAt 1097 = (183,91856)) :=
  ⟨wheelJump (n:=1093) 4 0 1093 423 s1093.down (by decide) (by decide +kernel) (by decide)⟩

private def s1098 : PLift (exactAt 1098 = (184,92953)) :=
  ⟨wheelJump (n:=1097) 1 0 1097 517 s1097.down (by decide) (by decide +kernel) (by decide)⟩

private def s1103 : PLift (exactAt 1103 = (184,92953)) :=
  ⟨wheelJump (n:=1098) 5 0 1 0 s1098.down (by decide) (by decide +kernel) (by decide)⟩

private def s1109 : PLift (exactAt 1109 = (185,94056)) :=
  ⟨wheelJump (n:=1103) 6 0 1103 785 s1103.down (by decide) (by decide +kernel) (by decide)⟩

private def s1110 : PLift (exactAt 1110 = (186,95165)) :=
  ⟨wheelJump (n:=1109) 1 0 1109 742 s1109.down (by decide) (by decide +kernel) (by decide)⟩

private def s1117 : PLift (exactAt 1117 = (186,95165)) :=
  ⟨wheelJump (n:=1110) 7 5 1 0 s1110.down (by decide) (by decide +kernel) (by decide)⟩

private def s1118 : PLift (exactAt 1118 = (187,96282)) :=
  ⟨wheelJump (n:=1117) 1 0 1117 1067 s1117.down (by decide) (by decide +kernel) (by decide)⟩

private def s1123 : PLift (exactAt 1123 = (187,96282)) :=
  ⟨wheelJump (n:=1118) 5 9 1 0 s1118.down (by decide) (by decide +kernel) (by decide)⟩

private def s1129 : PLift (exactAt 1129 = (188,97405)) :=
  ⟨wheelJump (n:=1123) 6 0 1123 335 s1123.down (by decide) (by decide +kernel) (by decide)⟩

private def s1130 : PLift (exactAt 1130 = (189,98534)) :=
  ⟨wheelJump (n:=1129) 1 0 1129 795 s1129.down (by decide) (by decide +kernel) (by decide)⟩

private def s1146 : PLift (exactAt 1146 = (189,98534)) :=
  ⟨wheelJump (n:=1130) 16 2053 1 0 s1130.down (by decide) (by decide +kernel) (by decide)⟩

private def s1151 : PLift (exactAt 1151 = (189,98534)) :=
  ⟨wheelJump (n:=1146) 5 15 1 0 s1146.down (by decide) (by decide +kernel) (by decide)⟩

private def s1153 : PLift (exactAt 1153 = (190,99685)) :=
  ⟨wheelJump (n:=1151) 2 0 1151 1026 s1151.down (by decide) (by decide +kernel) (by decide)⟩

private def s1163 : PLift (exactAt 1163 = (191,100838)) :=
  ⟨wheelJump (n:=1153) 10 591360 1153 202 s1153.down (by decide) (by decide +kernel) (by decide)⟩

private def s1171 : PLift (exactAt 1171 = (192,102001)) :=
  ⟨wheelJump (n:=1163) 8 0 1163 703 s1163.down (by decide) (by decide +kernel) (by decide)⟩

private def s1181 : PLift (exactAt 1181 = (193,103172)) :=
  ⟨wheelJump (n:=1171) 10 1280 1171 237 s1171.down (by decide) (by decide +kernel) (by decide)⟩

private def s1182 : PLift (exactAt 1182 = (194,104353)) :=
  ⟨wheelJump (n:=1181) 1 0 1181 777 s1181.down (by decide) (by decide +kernel) (by decide)⟩

private def s1187 : PLift (exactAt 1187 = (194,104353)) :=
  ⟨wheelJump (n:=1182) 5 0 1 0 s1182.down (by decide) (by decide +kernel) (by decide)⟩

private def s1188 : PLift (exactAt 1188 = (195,105540)) :=
  ⟨wheelJump (n:=1187) 1 0 1187 372 s1187.down (by decide) (by decide +kernel) (by decide)⟩

private def s1193 : PLift (exactAt 1193 = (195,105540)) :=
  ⟨wheelJump (n:=1188) 5 14 1 0 s1188.down (by decide) (by decide +kernel) (by decide)⟩

private def s1194 : PLift (exactAt 1194 = (196,106733)) :=
  ⟨wheelJump (n:=1193) 1 0 1193 580 s1193.down (by decide) (by decide +kernel) (by decide)⟩

private def s1201 : PLift (exactAt 1201 = (196,106733)) :=
  ⟨wheelJump (n:=1194) 7 5 1 0 s1194.down (by decide) (by decide +kernel) (by decide)⟩

private def s1213 : PLift (exactAt 1213 = (197,107934)) :=
  ⟨wheelJump (n:=1201) 12 2048 1201 545 s1201.down (by decide) (by decide +kernel) (by decide)⟩

private def s1217 : PLift (exactAt 1217 = (198,109147)) :=
  ⟨wheelJump (n:=1213) 4 0 1213 502 s1213.down (by decide) (by decide +kernel) (by decide)⟩

private def s1218 : PLift (exactAt 1218 = (199,110364)) :=
  ⟨wheelJump (n:=1217) 1 0 1217 613 s1217.down (by decide) (by decide +kernel) (by decide)⟩

private def s1223 : PLift (exactAt 1223 = (199,110364)) :=
  ⟨wheelJump (n:=1218) 5 11 1 0 s1218.down (by decide) (by decide +kernel) (by decide)⟩

private def s1224 : PLift (exactAt 1224 = (200,111587)) :=
  ⟨wheelJump (n:=1223) 1 0 1223 633 s1223.down (by decide) (by decide +kernel) (by decide)⟩

private def s1229 : PLift (exactAt 1229 = (200,111587)) :=
  ⟨wheelJump (n:=1224) 5 0 1 0 s1224.down (by decide) (by decide +kernel) (by decide)⟩

private def s1230 : PLift (exactAt 1230 = (201,112816)) :=
  ⟨wheelJump (n:=1229) 1 0 1229 798 s1229.down (by decide) (by decide +kernel) (by decide)⟩

private def s1231 : PLift (exactAt 1231 = (201,112816)) :=
  ⟨wheelJump (n:=1230) 1 0 1 0 s1230.down (by decide) (by decide +kernel) (by decide)⟩

private def s1232 : PLift (exactAt 1232 = (202,114047)) :=
  ⟨wheelJump (n:=1231) 1 0 1231 713 s1231.down (by decide) (by decide +kernel) (by decide)⟩

private def s1237 : PLift (exactAt 1237 = (202,114047)) :=
  ⟨wheelJump (n:=1232) 5 0 1 0 s1232.down (by decide) (by decide +kernel) (by decide)⟩

private def s1238 : PLift (exactAt 1238 = (203,115284)) :=
  ⟨wheelJump (n:=1237) 1 0 1237 485 s1237.down (by decide) (by decide +kernel) (by decide)⟩

private def s1249 : PLift (exactAt 1249 = (203,115284)) :=
  ⟨wheelJump (n:=1238) 11 918792 1 0 s1238.down (by decide) (by decide +kernel) (by decide)⟩

private def s1259 : PLift (exactAt 1259 = (204,116533)) :=
  ⟨wheelJump (n:=1249) 10 0 1249 340 s1249.down (by decide) (by decide +kernel) (by decide)⟩

private def s1260 : PLift (exactAt 1260 = (205,117792)) :=
  ⟨wheelJump (n:=1259) 1 0 1259 1066 s1259.down (by decide) (by decide +kernel) (by decide)⟩

private def s1277 : PLift (exactAt 1277 = (205,117792)) :=
  ⟨wheelJump (n:=1260) 17 593670 1 0 s1260.down (by decide) (by decide +kernel) (by decide)⟩

private def s1279 : PLift (exactAt 1279 = (206,119069)) :=
  ⟨wheelJump (n:=1277) 2 0 1277 413 s1277.down (by decide) (by decide +kernel) (by decide)⟩

private def s1280 : PLift (exactAt 1280 = (207,120348)) :=
  ⟨wheelJump (n:=1279) 1 0 1279 744 s1279.down (by decide) (by decide +kernel) (by decide)⟩

private def s1283 : PLift (exactAt 1283 = (207,120348)) :=
  ⟨wheelJump (n:=1280) 3 0 1 0 s1280.down (by decide) (by decide +kernel) (by decide)⟩

private def s1289 : PLift (exactAt 1289 = (208,121631)) :=
  ⟨wheelJump (n:=1283) 6 0 1283 553 s1283.down (by decide) (by decide +kernel) (by decide)⟩

private def s1290 : PLift (exactAt 1290 = (209,122920)) :=
  ⟨wheelJump (n:=1289) 1 0 1289 103 s1289.down (by decide) (by decide +kernel) (by decide)⟩

private def s1291 : PLift (exactAt 1291 = (209,122920)) :=
  ⟨wheelJump (n:=1290) 1 0 1 0 s1290.down (by decide) (by decide +kernel) (by decide)⟩

private def s1292 : PLift (exactAt 1292 = (210,124211)) :=
  ⟨wheelJump (n:=1291) 1 0 1291 601 s1291.down (by decide) (by decide +kernel) (by decide)⟩

private def s1297 : PLift (exactAt 1297 = (210,124211)) :=
  ⟨wheelJump (n:=1292) 5 0 1 0 s1292.down (by decide) (by decide +kernel) (by decide)⟩

private def s1301 : PLift (exactAt 1301 = (211,125508)) :=
  ⟨wheelJump (n:=1297) 4 0 1297 251 s1297.down (by decide) (by decide +kernel) (by decide)⟩

private def s1302 : PLift (exactAt 1302 = (212,126809)) :=
  ⟨wheelJump (n:=1301) 1 0 1301 753 s1301.down (by decide) (by decide +kernel) (by decide)⟩

private def s1303 : PLift (exactAt 1303 = (212,126809)) :=
  ⟨wheelJump (n:=1302) 1 0 1 0 s1302.down (by decide) (by decide +kernel) (by decide)⟩

private def s1304 : PLift (exactAt 1304 = (213,128112)) :=
  ⟨wheelJump (n:=1303) 1 0 1303 439 s1303.down (by decide) (by decide +kernel) (by decide)⟩

private def s1307 : PLift (exactAt 1307 = (213,128112)) :=
  ⟨wheelJump (n:=1304) 3 0 1 0 s1304.down (by decide) (by decide +kernel) (by decide)⟩

private def s1319 : PLift (exactAt 1319 = (214,129419)) :=
  ⟨wheelJump (n:=1307) 12 1536 1307 410 s1307.down (by decide) (by decide +kernel) (by decide)⟩

private def s1321 : PLift (exactAt 1321 = (215,130738)) :=
  ⟨wheelJump (n:=1319) 2 0 1319 932 s1319.down (by decide) (by decide +kernel) (by decide)⟩

private def s1327 : PLift (exactAt 1327 = (216,132059)) :=
  ⟨wheelJump (n:=1321) 6 0 1321 385 s1321.down (by decide) (by decide +kernel) (by decide)⟩

private def s1361 : PLift (exactAt 1361 = (217,133386)) :=
  ⟨wheelJump (n:=1327) 34 3106154809853184 1327 8 s1327.down (by decide) (by decide +kernel) (by decide)⟩

private def s1362 : PLift (exactAt 1362 = (218,134747)) :=
  ⟨wheelJump (n:=1361) 1 0 1361 887 s1361.down (by decide) (by decide +kernel) (by decide)⟩

private def s1367 : PLift (exactAt 1367 = (218,134747)) :=
  ⟨wheelJump (n:=1362) 5 14 1 0 s1362.down (by decide) (by decide +kernel) (by decide)⟩

private def s1373 : PLift (exactAt 1373 = (219,136114)) :=
  ⟨wheelJump (n:=1367) 6 4608 1367 549 s1367.down (by decide) (by decide +kernel) (by decide)⟩

private def s1381 : PLift (exactAt 1381 = (220,137487)) :=
  ⟨wheelJump (n:=1373) 8 0 1373 211 s1373.down (by decide) (by decide +kernel) (by decide)⟩

private def s1382 : PLift (exactAt 1382 = (221,138868)) :=
  ⟨wheelJump (n:=1381) 1 0 1381 142 s1381.down (by decide) (by decide +kernel) (by decide)⟩

private def s1399 : PLift (exactAt 1399 = (221,138868)) :=
  ⟨wheelJump (n:=1382) 17 329225 1 0 s1382.down (by decide) (by decide +kernel) (by decide)⟩

private def s1409 : PLift (exactAt 1409 = (222,140267)) :=
  ⟨wheelJump (n:=1399) 10 2816 1399 258 s1399.down (by decide) (by decide +kernel) (by decide)⟩

private def s1423 : PLift (exactAt 1423 = (223,141676)) :=
  ⟨wheelJump (n:=1409) 14 395264 1409 499 s1409.down (by decide) (by decide +kernel) (by decide)⟩

private def s1427 : PLift (exactAt 1427 = (224,143099)) :=
  ⟨wheelJump (n:=1423) 4 0 1423 1019 s1423.down (by decide) (by decide +kernel) (by decide)⟩

private def s1429 : PLift (exactAt 1429 = (225,144526)) :=
  ⟨wheelJump (n:=1427) 2 0 1427 499 s1427.down (by decide) (by decide +kernel) (by decide)⟩

private def s1433 : PLift (exactAt 1433 = (226,145955)) :=
  ⟨wheelJump (n:=1429) 4 0 1429 286 s1429.down (by decide) (by decide +kernel) (by decide)⟩

private def s1439 : PLift (exactAt 1439 = (227,147388)) :=
  ⟨wheelJump (n:=1433) 6 0 1433 1233 s1433.down (by decide) (by decide +kernel) (by decide)⟩

private def s1447 : PLift (exactAt 1447 = (228,148827)) :=
  ⟨wheelJump (n:=1439) 8 1280 1439 893 s1439.down (by decide) (by decide +kernel) (by decide)⟩

private def s1448 : PLift (exactAt 1448 = (229,150274)) :=
  ⟨wheelJump (n:=1447) 1 0 1447 1390 s1447.down (by decide) (by decide +kernel) (by decide)⟩

private def s1451 : PLift (exactAt 1451 = (229,150274)) :=
  ⟨wheelJump (n:=1448) 3 0 1 0 s1448.down (by decide) (by decide +kernel) (by decide)⟩

private def s1453 : PLift (exactAt 1453 = (230,151725)) :=
  ⟨wheelJump (n:=1451) 2 0 1451 116 s1451.down (by decide) (by decide +kernel) (by decide)⟩

private def s1454 : PLift (exactAt 1454 = (231,153178)) :=
  ⟨wheelJump (n:=1453) 1 0 1453 603 s1453.down (by decide) (by decide +kernel) (by decide)⟩

private def s1459 : PLift (exactAt 1459 = (231,153178)) :=
  ⟨wheelJump (n:=1454) 5 15 1 0 s1454.down (by decide) (by decide +kernel) (by decide)⟩

private def s1471 : PLift (exactAt 1471 = (232,154637)) :=
  ⟨wheelJump (n:=1459) 12 1536 1459 1110 s1459.down (by decide) (by decide +kernel) (by decide)⟩

private def s1481 : PLift (exactAt 1481 = (233,156108)) :=
  ⟨wheelJump (n:=1471) 10 0 1471 1069 s1471.down (by decide) (by decide +kernel) (by decide)⟩

private def s1482 : PLift (exactAt 1482 = (234,157589)) :=
  ⟨wheelJump (n:=1481) 1 0 1481 854 s1481.down (by decide) (by decide +kernel) (by decide)⟩

private def s1483 : PLift (exactAt 1483 = (234,157589)) :=
  ⟨wheelJump (n:=1482) 1 0 1 0 s1482.down (by decide) (by decide +kernel) (by decide)⟩

private def s1487 : PLift (exactAt 1487 = (235,159072)) :=
  ⟨wheelJump (n:=1483) 4 0 1483 1276 s1483.down (by decide) (by decide +kernel) (by decide)⟩

private def s1489 : PLift (exactAt 1489 = (236,160559)) :=
  ⟨wheelJump (n:=1487) 2 0 1487 483 s1487.down (by decide) (by decide +kernel) (by decide)⟩

private def s1490 : PLift (exactAt 1490 = (237,162048)) :=
  ⟨wheelJump (n:=1489) 1 0 1489 485 s1489.down (by decide) (by decide +kernel) (by decide)⟩

private def s1493 : PLift (exactAt 1493 = (237,162048)) :=
  ⟨wheelJump (n:=1490) 3 0 1 0 s1490.down (by decide) (by decide +kernel) (by decide)⟩

private def s1499 : PLift (exactAt 1499 = (238,163541)) :=
  ⟨wheelJump (n:=1493) 6 0 1493 724 s1493.down (by decide) (by decide +kernel) (by decide)⟩

private def s1500 : PLift (exactAt 1500 = (239,165040)) :=
  ⟨wheelJump (n:=1499) 1 0 1499 259 s1499.down (by decide) (by decide +kernel) (by decide)⟩

private def s1511 : PLift (exactAt 1511 = (239,165040)) :=
  ⟨wheelJump (n:=1500) 11 1289 1 0 s1500.down (by decide) (by decide +kernel) (by decide)⟩

private def s1512 : PLift (exactAt 1512 = (240,166551)) :=
  ⟨wheelJump (n:=1511) 1 0 1511 98 s1511.down (by decide) (by decide +kernel) (by decide)⟩

private def s1523 : PLift (exactAt 1523 = (240,166551)) :=
  ⟨wheelJump (n:=1512) 11 4616 1 0 s1512.down (by decide) (by decide +kernel) (by decide)⟩

private def s1528 : PLift (exactAt 1528 = (241,168074)) :=
  ⟨wheelJump (n:=1523) 5 0 1523 1191 s1523.down (by decide) (by decide +kernel) (by decide)⟩

private def s1531 : PLift (exactAt 1531 = (241,168074)) :=
  ⟨wheelJump (n:=1528) 3 5 1 0 s1528.down (by decide) (by decide +kernel) (by decide)⟩

private def s1543 : PLift (exactAt 1543 = (242,169605)) :=
  ⟨wheelJump (n:=1531) 12 724480 1531 1345 s1531.down (by decide) (by decide +kernel) (by decide)⟩

private def s1549 : PLift (exactAt 1549 = (243,171148)) :=
  ⟨wheelJump (n:=1543) 6 0 1543 1388 s1543.down (by decide) (by decide +kernel) (by decide)⟩

private def s1553 : PLift (exactAt 1553 = (244,172697)) :=
  ⟨wheelJump (n:=1549) 4 0 1549 211 s1549.down (by decide) (by decide +kernel) (by decide)⟩

private def s1559 : PLift (exactAt 1559 = (245,174250)) :=
  ⟨wheelJump (n:=1553) 6 0 1553 923 s1553.down (by decide) (by decide +kernel) (by decide)⟩

private def s1567 : PLift (exactAt 1567 = (246,175809)) :=
  ⟨wheelJump (n:=1559) 8 0 1559 883 s1559.down (by decide) (by decide +kernel) (by decide)⟩

private def s1571 : PLift (exactAt 1571 = (247,177376)) :=
  ⟨wheelJump (n:=1567) 4 0 1567 1462 s1567.down (by decide) (by decide +kernel) (by decide)⟩

private def s1579 : PLift (exactAt 1579 = (248,178947)) :=
  ⟨wheelJump (n:=1571) 8 591104 1571 860 s1571.down (by decide) (by decide +kernel) (by decide)⟩

private def s1583 : PLift (exactAt 1583 = (249,180526)) :=
  ⟨wheelJump (n:=1579) 4 0 1579 931 s1579.down (by decide) (by decide +kernel) (by decide)⟩

private def s1597 : PLift (exactAt 1597 = (250,182109)) :=
  ⟨wheelJump (n:=1583) 14 4608 1583 1512 s1583.down (by decide) (by decide +kernel) (by decide)⟩

private def s1598 : PLift (exactAt 1598 = (251,183706)) :=
  ⟨wheelJump (n:=1597) 1 0 1597 838 s1597.down (by decide) (by decide +kernel) (by decide)⟩

private def s1601 : PLift (exactAt 1601 = (251,183706)) :=
  ⟨wheelJump (n:=1598) 3 0 1 0 s1598.down (by decide) (by decide +kernel) (by decide)⟩

private def s1602 : PLift (exactAt 1602 = (252,185307)) :=
  ⟨wheelJump (n:=1601) 1 0 1601 336 s1601.down (by decide) (by decide +kernel) (by decide)⟩

private def s1607 : PLift (exactAt 1607 = (252,185307)) :=
  ⟨wheelJump (n:=1602) 5 0 1 0 s1602.down (by decide) (by decide +kernel) (by decide)⟩

private def s1609 : PLift (exactAt 1609 = (253,186914)) :=
  ⟨wheelJump (n:=1607) 2 0 1607 823 s1607.down (by decide) (by decide +kernel) (by decide)⟩

private def s1613 : PLift (exactAt 1613 = (254,188523)) :=
  ⟨wheelJump (n:=1609) 4 0 1609 588 s1609.down (by decide) (by decide +kernel) (by decide)⟩

private def s1619 : PLift (exactAt 1619 = (255,190136)) :=
  ⟨wheelJump (n:=1613) 6 0 1613 1193 s1613.down (by decide) (by decide +kernel) (by decide)⟩

private def s1621 : PLift (exactAt 1621 = (256,191755)) :=
  ⟨wheelJump (n:=1619) 2 0 1619 801 s1619.down (by decide) (by decide +kernel) (by decide)⟩

private def s1627 : PLift (exactAt 1627 = (257,193376)) :=
  ⟨wheelJump (n:=1621) 6 0 1621 59 s1621.down (by decide) (by decide +kernel) (by decide)⟩

private def s1628 : PLift (exactAt 1628 = (258,195003)) :=
  ⟨wheelJump (n:=1627) 1 0 1627 607 s1627.down (by decide) (by decide +kernel) (by decide)⟩

private def s1637 : PLift (exactAt 1637 = (258,195003)) :=
  ⟨wheelJump (n:=1628) 9 11 1 0 s1628.down (by decide) (by decide +kernel) (by decide)⟩

private def s1638 : PLift (exactAt 1638 = (259,196640)) :=
  ⟨wheelJump (n:=1637) 1 0 1637 585 s1637.down (by decide) (by decide +kernel) (by decide)⟩

private def s1657 : PLift (exactAt 1657 = (259,196640)) :=
  ⟨wheelJump (n:=1638) 19 101191429 1 0 s1638.down (by decide) (by decide +kernel) (by decide)⟩

private def s1658 : PLift (exactAt 1658 = (260,198297)) :=
  ⟨wheelJump (n:=1657) 1 0 1657 1095 s1657.down (by decide) (by decide +kernel) (by decide)⟩

private def s1663 : PLift (exactAt 1663 = (260,198297)) :=
  ⟨wheelJump (n:=1658) 5 5 1 0 s1658.down (by decide) (by decide +kernel) (by decide)⟩

private def s1667 : PLift (exactAt 1667 = (261,199960)) :=
  ⟨wheelJump (n:=1663) 4 0 1663 613 s1663.down (by decide) (by decide +kernel) (by decide)⟩

private def s1668 : PLift (exactAt 1668 = (262,201627)) :=
  ⟨wheelJump (n:=1667) 1 0 1667 1571 s1667.down (by decide) (by decide +kernel) (by decide)⟩

private def s1669 : PLift (exactAt 1669 = (262,201627)) :=
  ⟨wheelJump (n:=1668) 1 0 1 0 s1668.down (by decide) (by decide +kernel) (by decide)⟩

private def s1693 : PLift (exactAt 1693 = (263,203296)) :=
  ⟨wheelJump (n:=1669) 24 152308480 1669 1101 s1669.down (by decide) (by decide +kernel) (by decide)⟩

private def s1694 : PLift (exactAt 1694 = (264,204989)) :=
  ⟨wheelJump (n:=1693) 1 0 1693 694 s1693.down (by decide) (by decide +kernel) (by decide)⟩

private def s1697 : PLift (exactAt 1697 = (264,204989)) :=
  ⟨wheelJump (n:=1694) 3 0 1 0 s1694.down (by decide) (by decide +kernel) (by decide)⟩

private def s1699 : PLift (exactAt 1699 = (265,206686)) :=
  ⟨wheelJump (n:=1697) 2 0 1697 1118 s1697.down (by decide) (by decide +kernel) (by decide)⟩

private def s1700 : PLift (exactAt 1700 = (266,208385)) :=
  ⟨wheelJump (n:=1699) 1 0 1699 1387 s1699.down (by decide) (by decide +kernel) (by decide)⟩

private def s1709 : PLift (exactAt 1709 = (266,208385)) :=
  ⟨wheelJump (n:=1700) 9 6 1 0 s1700.down (by decide) (by decide +kernel) (by decide)⟩

private def s1710 : PLift (exactAt 1710 = (267,210094)) :=
  ⟨wheelJump (n:=1709) 1 0 1709 538 s1709.down (by decide) (by decide +kernel) (by decide)⟩

private def s1721 : PLift (exactAt 1721 = (267,210094)) :=
  ⟨wheelJump (n:=1710) 11 2062 1 0 s1710.down (by decide) (by decide +kernel) (by decide)⟩

private def s1722 : PLift (exactAt 1722 = (268,211815)) :=
  ⟨wheelJump (n:=1721) 1 0 1721 1041 s1721.down (by decide) (by decide +kernel) (by decide)⟩

private def s1723 : PLift (exactAt 1723 = (268,211815)) :=
  ⟨wheelJump (n:=1722) 1 0 1 0 s1722.down (by decide) (by decide +kernel) (by decide)⟩

private def s1733 : PLift (exactAt 1733 = (269,213538)) :=
  ⟨wheelJump (n:=1723) 10 1280 1723 86 s1723.down (by decide) (by decide +kernel) (by decide)⟩

private def s1741 : PLift (exactAt 1741 = (270,215271)) :=
  ⟨wheelJump (n:=1733) 8 4608 1733 1306 s1733.down (by decide) (by decide +kernel) (by decide)⟩

private def s1742 : PLift (exactAt 1742 = (271,217012)) :=
  ⟨wheelJump (n:=1741) 1 0 1741 960 s1741.down (by decide) (by decide +kernel) (by decide)⟩

private def s1747 : PLift (exactAt 1747 = (271,217012)) :=
  ⟨wheelJump (n:=1742) 5 0 1 0 s1742.down (by decide) (by decide +kernel) (by decide)⟩

private def s1748 : PLift (exactAt 1748 = (272,218759)) :=
  ⟨wheelJump (n:=1747) 1 0 1747 1315 s1747.down (by decide) (by decide +kernel) (by decide)⟩

private def s1753 : PLift (exactAt 1753 = (272,218759)) :=
  ⟨wheelJump (n:=1748) 5 8 1 0 s1748.down (by decide) (by decide +kernel) (by decide)⟩

private def s1754 : PLift (exactAt 1754 = (273,220512)) :=
  ⟨wheelJump (n:=1753) 1 0 1753 289 s1753.down (by decide) (by decide +kernel) (by decide)⟩

private def s1759 : PLift (exactAt 1759 = (273,220512)) :=
  ⟨wheelJump (n:=1754) 5 0 1 0 s1754.down (by decide) (by decide +kernel) (by decide)⟩

private def s1777 : PLift (exactAt 1777 = (274,222271)) :=
  ⟨wheelJump (n:=1759) 18 922624 1759 1400 s1759.down (by decide) (by decide +kernel) (by decide)⟩

private def s1783 : PLift (exactAt 1783 = (275,224048)) :=
  ⟨wheelJump (n:=1777) 6 1536 1777 496 s1777.down (by decide) (by decide +kernel) (by decide)⟩

private def s1787 : PLift (exactAt 1787 = (276,225831)) :=
  ⟨wheelJump (n:=1783) 4 0 1783 2 s1783.down (by decide) (by decide +kernel) (by decide)⟩

private def s1789 : PLift (exactAt 1789 = (277,227618)) :=
  ⟨wheelJump (n:=1787) 2 0 1787 354 s1787.down (by decide) (by decide +kernel) (by decide)⟩

private def s1790 : PLift (exactAt 1790 = (278,229407)) :=
  ⟨wheelJump (n:=1789) 1 0 1789 1618 s1789.down (by decide) (by decide +kernel) (by decide)⟩

private def s1801 : PLift (exactAt 1801 = (278,229407)) :=
  ⟨wheelJump (n:=1790) 11 5 1 0 s1790.down (by decide) (by decide +kernel) (by decide)⟩

private def s1811 : PLift (exactAt 1811 = (279,231208)) :=
  ⟨wheelJump (n:=1801) 10 1536 1801 1634 s1801.down (by decide) (by decide +kernel) (by decide)⟩

private def s1812 : PLift (exactAt 1812 = (280,233019)) :=
  ⟨wheelJump (n:=1811) 1 0 1811 391 s1811.down (by decide) (by decide +kernel) (by decide)⟩

private def s1823 : PLift (exactAt 1823 = (280,233019)) :=
  ⟨wheelJump (n:=1812) 11 2059 1 0 s1812.down (by decide) (by decide +kernel) (by decide)⟩

private def s1831 : PLift (exactAt 1831 = (281,234842)) :=
  ⟨wheelJump (n:=1823) 8 3840 1823 608 s1823.down (by decide) (by decide +kernel) (by decide)⟩

private def s1847 : PLift (exactAt 1847 = (282,236673)) :=
  ⟨wheelJump (n:=1831) 16 591104 1831 696 s1831.down (by decide) (by decide +kernel) (by decide)⟩

private def s1861 : PLift (exactAt 1861 = (283,238520)) :=
  ⟨wheelJump (n:=1847) 14 84415744 1847 27 s1847.down (by decide) (by decide +kernel) (by decide)⟩

private def s1867 : PLift (exactAt 1867 = (284,240381)) :=
  ⟨wheelJump (n:=1861) 6 0 1861 1431 s1861.down (by decide) (by decide +kernel) (by decide)⟩

private def s1871 : PLift (exactAt 1871 = (285,242248)) :=
  ⟨wheelJump (n:=1867) 4 0 1867 672 s1867.down (by decide) (by decide +kernel) (by decide)⟩

private def s1873 : PLift (exactAt 1873 = (286,244119)) :=
  ⟨wheelJump (n:=1871) 2 0 1871 1780 s1871.down (by decide) (by decide +kernel) (by decide)⟩

private def s1874 : PLift (exactAt 1874 = (287,245992)) :=
  ⟨wheelJump (n:=1873) 1 0 1873 1325 s1873.down (by decide) (by decide +kernel) (by decide)⟩

private def s1877 : PLift (exactAt 1877 = (287,245992)) :=
  ⟨wheelJump (n:=1874) 3 0 1 0 s1874.down (by decide) (by decide +kernel) (by decide)⟩

private def s1879 : PLift (exactAt 1879 = (288,247869)) :=
  ⟨wheelJump (n:=1877) 2 0 1877 576 s1877.down (by decide) (by decide +kernel) (by decide)⟩

private def s1880 : PLift (exactAt 1880 = (289,249748)) :=
  ⟨wheelJump (n:=1879) 1 0 1879 1296 s1879.down (by decide) (by decide +kernel) (by decide)⟩

private def s1889 : PLift (exactAt 1889 = (289,249748)) :=
  ⟨wheelJump (n:=1880) 9 0 1 0 s1880.down (by decide) (by decide +kernel) (by decide)⟩

private def s1890 : PLift (exactAt 1890 = (290,251637)) :=
  ⟨wheelJump (n:=1889) 1 0 1889 459 s1889.down (by decide) (by decide +kernel) (by decide)⟩

private def s1901 : PLift (exactAt 1901 = (290,251637)) :=
  ⟨wheelJump (n:=1890) 11 15 1 0 s1890.down (by decide) (by decide +kernel) (by decide)⟩

private def s1907 : PLift (exactAt 1907 = (291,253538)) :=
  ⟨wheelJump (n:=1901) 6 1280 1901 887 s1901.down (by decide) (by decide +kernel) (by decide)⟩

private def s1908 : PLift (exactAt 1908 = (292,255445)) :=
  ⟨wheelJump (n:=1907) 1 0 1907 393 s1907.down (by decide) (by decide +kernel) (by decide)⟩

private def s1910 : PLift (exactAt 1910 = (292,255445)) :=
  ⟨wheelJump (n:=1908) 2 11 1 0 s1908.down (by decide) (by decide +kernel) (by decide)⟩

private def s1913 : PLift (exactAt 1913 = (292,255445)) :=
  ⟨wheelJump (n:=1910) 3 0 1 0 s1910.down (by decide) (by decide +kernel) (by decide)⟩

private def s1914 : PLift (exactAt 1914 = (293,257358)) :=
  ⟨wheelJump (n:=1913) 1 0 1913 393 s1913.down (by decide) (by decide +kernel) (by decide)⟩

private def s1931 : PLift (exactAt 1931 = (293,257358)) :=
  ⟨wheelJump (n:=1914) 17 1312777 1 0 s1914.down (by decide) (by decide +kernel) (by decide)⟩

private def s1933 : PLift (exactAt 1933 = (294,259289)) :=
  ⟨wheelJump (n:=1931) 2 0 1931 1418 s1931.down (by decide) (by decide +kernel) (by decide)⟩

private def s1934 : PLift (exactAt 1934 = (295,261222)) :=
  ⟨wheelJump (n:=1933) 1 0 1933 1166 s1933.down (by decide) (by decide +kernel) (by decide)⟩

private def s1949 : PLift (exactAt 1949 = (295,261222)) :=
  ⟨wheelJump (n:=1934) 15 3590 1 0 s1934.down (by decide) (by decide +kernel) (by decide)⟩

private def s1951 : PLift (exactAt 1951 = (296,263171)) :=
  ⟨wheelJump (n:=1949) 2 0 1949 808 s1949.down (by decide) (by decide +kernel) (by decide)⟩

private def s1973 : PLift (exactAt 1973 = (297,265122)) :=
  ⟨wheelJump (n:=1951) 22 21576681728 1951 1340 s1951.down (by decide) (by decide +kernel) (by decide)⟩

private def s1979 : PLift (exactAt 1979 = (298,267095)) :=
  ⟨wheelJump (n:=1973) 6 0 1973 1529 s1973.down (by decide) (by decide +kernel) (by decide)⟩

private def s1987 : PLift (exactAt 1987 = (299,269074)) :=
  ⟨wheelJump (n:=1979) 8 0 1979 1598 s1979.down (by decide) (by decide +kernel) (by decide)⟩

private def s1993 : PLift (exactAt 1993 = (300,271061)) :=
  ⟨wheelJump (n:=1987) 6 1280 1987 998 s1987.down (by decide) (by decide +kernel) (by decide)⟩

private def s1994 : PLift (exactAt 1994 = (301,273054)) :=
  ⟨wheelJump (n:=1993) 1 0 1993 679 s1993.down (by decide) (by decide +kernel) (by decide)⟩

private def s1997 : PLift (exactAt 1997 = (301,273054)) :=
  ⟨wheelJump (n:=1994) 3 0 1 0 s1994.down (by decide) (by decide +kernel) (by decide)⟩

private def s1999 : PLift (exactAt 1999 = (302,275051)) :=
  ⟨wheelJump (n:=1997) 2 0 1997 751 s1997.down (by decide) (by decide +kernel) (by decide)⟩

private def s2000 : PLift (exactAt 2000 = (303,277050)) :=
  ⟨wheelJump (n:=1999) 1 0 1999 962 s1999.down (by decide) (by decide +kernel) (by decide)⟩

private def s2003 : PLift (exactAt 2003 = (303,277050)) :=
  ⟨wheelJump (n:=2000) 3 0 1 0 s2000.down (by decide) (by decide +kernel) (by decide)⟩

private def s2011 : PLift (exactAt 2011 = (304,279053)) :=
  ⟨wheelJump (n:=2003) 8 0 2003 1305 s2003.down (by decide) (by decide +kernel) (by decide)⟩

private def s2017 : PLift (exactAt 2017 = (305,281064)) :=
  ⟨wheelJump (n:=2011) 6 0 2011 1129 s2011.down (by decide) (by decide +kernel) (by decide)⟩

private def s2027 : PLift (exactAt 2027 = (306,283081)) :=
  ⟨wheelJump (n:=2017) 10 5376 2017 2001 s2017.down (by decide) (by decide +kernel) (by decide)⟩

private def s2028 : PLift (exactAt 2028 = (307,285108)) :=
  ⟨wheelJump (n:=2027) 1 0 2027 1779 s2027.down (by decide) (by decide +kernel) (by decide)⟩

private def s2029 : PLift (exactAt 2029 = (307,285108)) :=
  ⟨wheelJump (n:=2028) 1 0 1 0 s2028.down (by decide) (by decide +kernel) (by decide)⟩

private def s2039 : PLift (exactAt 2039 = (308,287137)) :=
  ⟨wheelJump (n:=2029) 10 2304 2029 709 s2029.down (by decide) (by decide +kernel) (by decide)⟩

private def s2053 : PLift (exactAt 2053 = (309,289176)) :=
  ⟨wheelJump (n:=2039) 14 722432 2039 125 s2039.down (by decide) (by decide +kernel) (by decide)⟩

private def s2054 : PLift (exactAt 2054 = (310,291229)) :=
  ⟨wheelJump (n:=2053) 1 0 2053 627 s2053.down (by decide) (by decide +kernel) (by decide)⟩

private def s2063 : PLift (exactAt 2063 = (310,291229)) :=
  ⟨wheelJump (n:=2054) 9 3589 1 0 s2054.down (by decide) (by decide +kernel) (by decide)⟩

private def s2069 : PLift (exactAt 2069 = (311,293292)) :=
  ⟨wheelJump (n:=2063) 6 0 2063 786 s2063.down (by decide) (by decide +kernel) (by decide)⟩

private def s2070 : PLift (exactAt 2070 = (312,295361)) :=
  ⟨wheelJump (n:=2069) 1 0 2069 1051 s2069.down (by decide) (by decide +kernel) (by decide)⟩

private def s2081 : PLift (exactAt 2081 = (312,295361)) :=
  ⟨wheelJump (n:=2070) 11 3849 1 0 s2070.down (by decide) (by decide +kernel) (by decide)⟩

private def s2083 : PLift (exactAt 2083 = (313,297442)) :=
  ⟨wheelJump (n:=2081) 2 0 2081 1191 s2081.down (by decide) (by decide +kernel) (by decide)⟩

private def s2087 : PLift (exactAt 2087 = (314,299525)) :=
  ⟨wheelJump (n:=2083) 4 0 2083 574 s2083.down (by decide) (by decide +kernel) (by decide)⟩

private def s2089 : PLift (exactAt 2089 = (315,301612)) :=
  ⟨wheelJump (n:=2087) 2 0 2087 336 s2087.down (by decide) (by decide +kernel) (by decide)⟩

private def s2090 : PLift (exactAt 2090 = (316,303701)) :=
  ⟨wheelJump (n:=2089) 1 0 2089 580 s2089.down (by decide) (by decide +kernel) (by decide)⟩

private def s2099 : PLift (exactAt 2099 = (316,303701)) :=
  ⟨wheelJump (n:=2090) 9 0 1 0 s2090.down (by decide) (by decide +kernel) (by decide)⟩

private def s2111 : PLift (exactAt 2111 = (317,305800)) :=
  ⟨wheelJump (n:=2099) 12 1280 2099 1438 s2099.down (by decide) (by decide +kernel) (by decide)⟩

private def s2113 : PLift (exactAt 2113 = (318,307911)) :=
  ⟨wheelJump (n:=2111) 2 0 2111 364 s2111.down (by decide) (by decide +kernel) (by decide)⟩

private def s2129 : PLift (exactAt 2129 = (319,310024)) :=
  ⟨wheelJump (n:=2113) 16 84282880 2113 1460 s2113.down (by decide) (by decide +kernel) (by decide)⟩

private def s2130 : PLift (exactAt 2130 = (320,312153)) :=
  ⟨wheelJump (n:=2129) 1 0 2129 145 s2129.down (by decide) (by decide +kernel) (by decide)⟩

private def s2131 : PLift (exactAt 2131 = (320,312153)) :=
  ⟨wheelJump (n:=2130) 1 0 1 0 s2130.down (by decide) (by decide +kernel) (by decide)⟩

private def s2137 : PLift (exactAt 2137 = (321,314284)) :=
  ⟨wheelJump (n:=2131) 6 0 2131 810 s2131.down (by decide) (by decide +kernel) (by decide)⟩

private def s2138 : PLift (exactAt 2138 = (322,316421)) :=
  ⟨wheelJump (n:=2137) 1 0 2137 1385 s2137.down (by decide) (by decide +kernel) (by decide)⟩

private def s2141 : PLift (exactAt 2141 = (322,316421)) :=
  ⟨wheelJump (n:=2138) 3 0 1 0 s2138.down (by decide) (by decide +kernel) (by decide)⟩

private def s2142 : PLift (exactAt 2142 = (323,318562)) :=
  ⟨wheelJump (n:=2141) 1 0 2141 1274 s2141.down (by decide) (by decide +kernel) (by decide)⟩

private def s2143 : PLift (exactAt 2143 = (323,318562)) :=
  ⟨wheelJump (n:=2142) 1 0 1 0 s2142.down (by decide) (by decide +kernel) (by decide)⟩

private def s2153 : PLift (exactAt 2153 = (324,320705)) :=
  ⟨wheelJump (n:=2143) 10 2304 2143 8 s2143.down (by decide) (by decide +kernel) (by decide)⟩

private def s2154 : PLift (exactAt 2154 = (325,322858)) :=
  ⟨wheelJump (n:=2153) 1 0 2153 2129 s2153.down (by decide) (by decide +kernel) (by decide)⟩

private def s2161 : PLift (exactAt 2161 = (325,322858)) :=
  ⟨wheelJump (n:=2154) 7 8 1 0 s2154.down (by decide) (by decide +kernel) (by decide)⟩

private def s2179 : PLift (exactAt 2179 = (326,325019)) :=
  ⟨wheelJump (n:=2161) 18 335938816 2161 448 s2161.down (by decide) (by decide +kernel) (by decide)⟩

private def s2180 : PLift (exactAt 2180 = (327,327198)) :=
  ⟨wheelJump (n:=2179) 1 0 2179 458 s2179.down (by decide) (by decide +kernel) (by decide)⟩

private def s2203 : PLift (exactAt 2203 = (327,327198)) :=
  ⟨wheelJump (n:=2180) 23 252052754 1 0 s2180.down (by decide) (by decide +kernel) (by decide)⟩

private def s2207 : PLift (exactAt 2207 = (328,329401)) :=
  ⟨wheelJump (n:=2203) 4 0 2203 1436 s2203.down (by decide) (by decide +kernel) (by decide)⟩

private def s2213 : PLift (exactAt 2213 = (329,331608)) :=
  ⟨wheelJump (n:=2207) 6 5888 2207 2130 s2207.down (by decide) (by decide +kernel) (by decide)⟩

private def s2221 : PLift (exactAt 2221 = (330,333821)) :=
  ⟨wheelJump (n:=2213) 8 0 2213 505 s2213.down (by decide) (by decide +kernel) (by decide)⟩

private def s2237 : PLift (exactAt 2237 = (331,336042)) :=
  ⟨wheelJump (n:=2221) 16 722944 2221 819 s2221.down (by decide) (by decide +kernel) (by decide)⟩

private def s2239 : PLift (exactAt 2239 = (332,338279)) :=
  ⟨wheelJump (n:=2237) 2 0 2237 2105 s2237.down (by decide) (by decide +kernel) (by decide)⟩

private def s2243 : PLift (exactAt 2243 = (333,340518)) :=
  ⟨wheelJump (n:=2239) 4 0 2239 517 s2239.down (by decide) (by decide +kernel) (by decide)⟩

private def s2251 : PLift (exactAt 2251 = (334,342761)) :=
  ⟨wheelJump (n:=2243) 8 1536 2243 1249 s2243.down (by decide) (by decide +kernel) (by decide)⟩

private def s2267 : PLift (exactAt 2267 = (335,345012)) :=
  ⟨wheelJump (n:=2251) 16 987648 2251 295 s2251.down (by decide) (by decide +kernel) (by decide)⟩

private def s2268 : PLift (exactAt 2268 = (336,347279)) :=
  ⟨wheelJump (n:=2267) 1 0 2267 2007 s2267.down (by decide) (by decide +kernel) (by decide)⟩

private def s2269 : PLift (exactAt 2269 = (336,347279)) :=
  ⟨wheelJump (n:=2268) 1 0 1 0 s2268.down (by decide) (by decide +kernel) (by decide)⟩

private def s2273 : PLift (exactAt 2273 = (337,349548)) :=
  ⟨wheelJump (n:=2269) 4 0 2269 1541 s2269.down (by decide) (by decide +kernel) (by decide)⟩

private def s2281 : PLift (exactAt 2281 = (338,351821)) :=
  ⟨wheelJump (n:=2273) 8 5376 2273 141 s2273.down (by decide) (by decide +kernel) (by decide)⟩

private def s2287 : PLift (exactAt 2287 = (339,354102)) :=
  ⟨wheelJump (n:=2281) 6 0 2281 525 s2281.down (by decide) (by decide +kernel) (by decide)⟩

private def s2292 : PLift (exactAt 2292 = (340,356389)) :=
  ⟨wheelJump (n:=2287) 5 3584 2287 1720 s2287.down (by decide) (by decide +kernel) (by decide)⟩

private def s2293 : PLift (exactAt 2293 = (340,356389)) :=
  ⟨wheelJump (n:=2292) 1 0 1 0 s2292.down (by decide) (by decide +kernel) (by decide)⟩

private def s2297 : PLift (exactAt 2297 = (341,358682)) :=
  ⟨wheelJump (n:=2293) 4 0 2293 1285 s2293.down (by decide) (by decide +kernel) (by decide)⟩

private def s2309 : PLift (exactAt 2309 = (342,360979)) :=
  ⟨wheelJump (n:=2297) 12 1280 2297 1928 s2297.down (by decide) (by decide +kernel) (by decide)⟩

private def s2311 : PLift (exactAt 2311 = (343,363288)) :=
  ⟨wheelJump (n:=2309) 2 0 2309 951 s2309.down (by decide) (by decide +kernel) (by decide)⟩

private def s2333 : PLift (exactAt 2333 = (344,365599)) :=
  ⟨wheelJump (n:=2311) 22 34461123840 2311 1874 s2311.down (by decide) (by decide +kernel) (by decide)⟩

private def s2339 : PLift (exactAt 2339 = (345,367932)) :=
  ⟨wheelJump (n:=2333) 6 0 2333 2237 s2333.down (by decide) (by decide +kernel) (by decide)⟩

private def s2340 : PLift (exactAt 2340 = (346,370271)) :=
  ⟨wheelJump (n:=2339) 1 0 2339 1913 s2339.down (by decide) (by decide +kernel) (by decide)⟩

private def s2341 : PLift (exactAt 2341 = (346,370271)) :=
  ⟨wheelJump (n:=2340) 1 0 1 0 s2340.down (by decide) (by decide +kernel) (by decide)⟩

private def s2347 : PLift (exactAt 2347 = (347,372612)) :=
  ⟨wheelJump (n:=2341) 6 0 2341 2172 s2341.down (by decide) (by decide +kernel) (by decide)⟩

private def s2351 : PLift (exactAt 2351 = (348,374959)) :=
  ⟨wheelJump (n:=2347) 4 0 2347 1636 s2347.down (by decide) (by decide +kernel) (by decide)⟩

private def s2357 : PLift (exactAt 2357 = (349,377310)) :=
  ⟨wheelJump (n:=2351) 6 1536 2351 1212 s2351.down (by decide) (by decide +kernel) (by decide)⟩

private def s2371 : PLift (exactAt 2371 = (350,379667)) :=
  ⟨wheelJump (n:=2357) 14 722944 2357 1695 s2357.down (by decide) (by decide +kernel) (by decide)⟩

private def s2377 : PLift (exactAt 2377 = (351,382038)) :=
  ⟨wheelJump (n:=2371) 6 0 2371 537 s2371.down (by decide) (by decide +kernel) (by decide)⟩

private def s2381 : PLift (exactAt 2381 = (352,384415)) :=
  ⟨wheelJump (n:=2377) 4 0 2377 340 s2377.down (by decide) (by decide +kernel) (by decide)⟩

private def s2383 : PLift (exactAt 2383 = (353,386796)) :=
  ⟨wheelJump (n:=2381) 2 0 2381 775 s2381.down (by decide) (by decide +kernel) (by decide)⟩

private def s2384 : PLift (exactAt 2384 = (354,389179)) :=
  ⟨wheelJump (n:=2383) 1 0 2383 1153 s2383.down (by decide) (by decide +kernel) (by decide)⟩

private def s2389 : PLift (exactAt 2389 = (354,389179)) :=
  ⟨wheelJump (n:=2384) 5 0 1 0 s2384.down (by decide) (by decide +kernel) (by decide)⟩

private def s2393 : PLift (exactAt 2393 = (355,391568)) :=
  ⟨wheelJump (n:=2389) 4 0 2389 262 s2389.down (by decide) (by decide +kernel) (by decide)⟩

private def s2399 : PLift (exactAt 2399 = (356,393961)) :=
  ⟨wheelJump (n:=2393) 6 0 2393 654 s2393.down (by decide) (by decide +kernel) (by decide)⟩

private def s2400 : PLift (exactAt 2400 = (357,396360)) :=
  ⟨wheelJump (n:=2399) 1 0 2399 2232 s2399.down (by decide) (by decide +kernel) (by decide)⟩

private def s2411 : PLift (exactAt 2411 = (357,396360)) :=
  ⟨wheelJump (n:=2400) 11 14 1 0 s2400.down (by decide) (by decide +kernel) (by decide)⟩

private def s2417 : PLift (exactAt 2417 = (358,398771)) :=
  ⟨wheelJump (n:=2411) 6 2304 2411 2225 s2411.down (by decide) (by decide +kernel) (by decide)⟩

private def s2423 : PLift (exactAt 2423 = (359,401188)) :=
  ⟨wheelJump (n:=2417) 6 5120 2417 1804 s2417.down (by decide) (by decide +kernel) (by decide)⟩

private def s2437 : PLift (exactAt 2437 = (360,403611)) :=
  ⟨wheelJump (n:=2423) 14 1280 2423 2239 s2423.down (by decide) (by decide +kernel) (by decide)⟩

private def s2441 : PLift (exactAt 2441 = (361,406048)) :=
  ⟨wheelJump (n:=2437) 4 0 2437 797 s2437.down (by decide) (by decide +kernel) (by decide)⟩

private def s2447 : PLift (exactAt 2447 = (362,408489)) :=
  ⟨wheelJump (n:=2441) 6 0 2441 1748 s2441.down (by decide) (by decide +kernel) (by decide)⟩

private def s2459 : PLift (exactAt 2459 = (363,410936)) :=
  ⟨wheelJump (n:=2447) 12 331520 2447 1281 s2447.down (by decide) (by decide +kernel) (by decide)⟩

private def s2467 : PLift (exactAt 2467 = (364,413395)) :=
  ⟨wheelJump (n:=2459) 8 2816 2459 1436 s2459.down (by decide) (by decide +kernel) (by decide)⟩

private def s2473 : PLift (exactAt 2473 = (365,415862)) :=
  ⟨wheelJump (n:=2467) 6 0 2467 1808 s2467.down (by decide) (by decide +kernel) (by decide)⟩

private def s2477 : PLift (exactAt 2477 = (366,418335)) :=
  ⟨wheelJump (n:=2473) 4 0 2473 184 s2473.down (by decide) (by decide +kernel) (by decide)⟩

private def s2503 : PLift (exactAt 2503 = (367,420812)) :=
  ⟨wheelJump (n:=2477) 26 5635096027992576 2477 160 s2477.down (by decide) (by decide +kernel) (by decide)⟩

private def s2521 : PLift (exactAt 2521 = (368,423315)) :=
  ⟨wheelJump (n:=2503) 18 84282112 2503 837 s2503.down (by decide) (by decide +kernel) (by decide)⟩

private def s2531 : PLift (exactAt 2531 = (369,425836)) :=
  ⟨wheelJump (n:=2521) 10 0 2521 833 s2521.down (by decide) (by decide +kernel) (by decide)⟩

private def s2539 : PLift (exactAt 2539 = (370,428367)) :=
  ⟨wheelJump (n:=2531) 8 1378304 2531 1305 s2531.down (by decide) (by decide +kernel) (by decide)⟩

private def s2543 : PLift (exactAt 2543 = (371,430906)) :=
  ⟨wheelJump (n:=2539) 4 0 2539 1192 s2539.down (by decide) (by decide +kernel) (by decide)⟩

private def s2544 : PLift (exactAt 2544 = (372,433449)) :=
  ⟨wheelJump (n:=2543) 1 0 2543 1106 s2543.down (by decide) (by decide +kernel) (by decide)⟩

private def s2549 : PLift (exactAt 2549 = (372,433449)) :=
  ⟨wheelJump (n:=2544) 5 0 1 0 s2544.down (by decide) (by decide +kernel) (by decide)⟩

private def s2550 : PLift (exactAt 2550 = (373,435998)) :=
  ⟨wheelJump (n:=2549) 1 0 2549 1174 s2549.down (by decide) (by decide +kernel) (by decide)⟩

private def s2551 : PLift (exactAt 2551 = (373,435998)) :=
  ⟨wheelJump (n:=2550) 1 0 1 0 s2550.down (by decide) (by decide +kernel) (by decide)⟩

private def s2557 : PLift (exactAt 2557 = (374,438549)) :=
  ⟨wheelJump (n:=2551) 6 0 2551 2258 s2551.down (by decide) (by decide +kernel) (by decide)⟩

private def s2579 : PLift (exactAt 2579 = (375,441106)) :=
  ⟨wheelJump (n:=2557) 22 64559056384 2557 1305 s2557.down (by decide) (by decide +kernel) (by decide)⟩

private def s2580 : PLift (exactAt 2580 = (376,443685)) :=
  ⟨wheelJump (n:=2579) 1 0 2579 1353 s2579.down (by decide) (by decide +kernel) (by decide)⟩

private def s2591 : PLift (exactAt 2591 = (376,443685)) :=
  ⟨wheelJump (n:=2580) 11 1550 1 0 s2580.down (by decide) (by decide +kernel) (by decide)⟩

private def s2593 : PLift (exactAt 2593 = (377,446276)) :=
  ⟨wheelJump (n:=2591) 2 0 2591 1656 s2591.down (by decide) (by decide +kernel) (by decide)⟩

private def s2609 : PLift (exactAt 2609 = (378,448869)) :=
  ⟨wheelJump (n:=2593) 16 592640 2593 1853 s2593.down (by decide) (by decide +kernel) (by decide)⟩

private def s2617 : PLift (exactAt 2617 = (379,451478)) :=
  ⟨wheelJump (n:=2609) 8 0 2609 1629 s2609.down (by decide) (by decide +kernel) (by decide)⟩

private def s2621 : PLift (exactAt 2621 = (380,454095)) :=
  ⟨wheelJump (n:=2617) 4 0 2617 574 s2617.down (by decide) (by decide +kernel) (by decide)⟩

private def s2633 : PLift (exactAt 2633 = (381,456716)) :=
  ⟨wheelJump (n:=2621) 12 85071104 2621 812 s2621.down (by decide) (by decide +kernel) (by decide)⟩

private def s2647 : PLift (exactAt 2647 = (382,459349)) :=
  ⟨wheelJump (n:=2633) 14 2304 2633 2179 s2633.down (by decide) (by decide +kernel) (by decide)⟩

private def s2657 : PLift (exactAt 2657 = (383,461996)) :=
  ⟨wheelJump (n:=2647) 10 1280 2647 512 s2647.down (by decide) (by decide +kernel) (by decide)⟩

private def s2658 : PLift (exactAt 2658 = (384,464653)) :=
  ⟨wheelJump (n:=2657) 1 0 2657 246 s2657.down (by decide) (by decide +kernel) (by decide)⟩

private def s2659 : PLift (exactAt 2659 = (384,464653)) :=
  ⟨wheelJump (n:=2658) 1 0 1 0 s2658.down (by decide) (by decide +kernel) (by decide)⟩

private def s2663 : PLift (exactAt 2663 = (385,467312)) :=
  ⟨wheelJump (n:=2659) 4 0 2659 2565 s2659.down (by decide) (by decide +kernel) (by decide)⟩

private def s2664 : PLift (exactAt 2664 = (386,469975)) :=
  ⟨wheelJump (n:=2663) 1 0 2663 2478 s2663.down (by decide) (by decide +kernel) (by decide)⟩

private def s2671 : PLift (exactAt 2671 = (386,469975)) :=
  ⟨wheelJump (n:=2664) 7 8 1 0 s2664.down (by decide) (by decide +kernel) (by decide)⟩

private def s2674 : PLift (exactAt 2674 = (387,472646)) :=
  ⟨wheelJump (n:=2671) 3 0 2671 2173 s2671.down (by decide) (by decide +kernel) (by decide)⟩

private def s2677 : PLift (exactAt 2677 = (387,472646)) :=
  ⟨wheelJump (n:=2674) 3 0 1 0 s2674.down (by decide) (by decide +kernel) (by decide)⟩

private def s2683 : PLift (exactAt 2683 = (388,475323)) :=
  ⟨wheelJump (n:=2677) 6 0 2677 2277 s2677.down (by decide) (by decide +kernel) (by decide)⟩

private def s2684 : PLift (exactAt 2684 = (389,478006)) :=
  ⟨wheelJump (n:=2683) 1 0 2683 1319 s2683.down (by decide) (by decide +kernel) (by decide)⟩

private def s2687 : PLift (exactAt 2687 = (389,478006)) :=
  ⟨wheelJump (n:=2684) 3 0 1 0 s2684.down (by decide) (by decide +kernel) (by decide)⟩

private def s2689 : PLift (exactAt 2689 = (390,480693)) :=
  ⟨wheelJump (n:=2687) 2 0 2687 1015 s2687.down (by decide) (by decide +kernel) (by decide)⟩

private def s2693 : PLift (exactAt 2693 = (391,483382)) :=
  ⟨wheelJump (n:=2689) 4 0 2689 644 s2689.down (by decide) (by decide +kernel) (by decide)⟩

private def s2699 : PLift (exactAt 2699 = (392,486075)) :=
  ⟨wheelJump (n:=2693) 6 0 2693 2148 s2693.down (by decide) (by decide +kernel) (by decide)⟩

private def s2707 : PLift (exactAt 2707 = (393,488774)) :=
  ⟨wheelJump (n:=2699) 8 4608 2699 2283 s2699.down (by decide) (by decide +kernel) (by decide)⟩

private def s2711 : PLift (exactAt 2711 = (394,491481)) :=
  ⟨wheelJump (n:=2707) 4 0 2707 1882 s2707.down (by decide) (by decide +kernel) (by decide)⟩

private def s2713 : PLift (exactAt 2713 = (395,494192)) :=
  ⟨wheelJump (n:=2711) 2 0 2711 2460 s2711.down (by decide) (by decide +kernel) (by decide)⟩

private def s2719 : PLift (exactAt 2719 = (396,496905)) :=
  ⟨wheelJump (n:=2713) 6 1280 2713 90 s2713.down (by decide) (by decide +kernel) (by decide)⟩

private def s2729 : PLift (exactAt 2729 = (397,499624)) :=
  ⟨wheelJump (n:=2719) 10 0 2719 2237 s2719.down (by decide) (by decide +kernel) (by decide)⟩

private def s2731 : PLift (exactAt 2731 = (398,502353)) :=
  ⟨wheelJump (n:=2729) 2 0 2729 1265 s2729.down (by decide) (by decide +kernel) (by decide)⟩

private def s2741 : PLift (exactAt 2741 = (399,505084)) :=
  ⟨wheelJump (n:=2731) 10 0 2731 299 s2731.down (by decide) (by decide +kernel) (by decide)⟩

private def s2749 : PLift (exactAt 2749 = (400,507825)) :=
  ⟨wheelJump (n:=2741) 8 1312256 2741 249 s2741.down (by decide) (by decide +kernel) (by decide)⟩

private def s2753 : PLift (exactAt 2753 = (401,510574)) :=
  ⟨wheelJump (n:=2749) 4 0 2749 481 s2749.down (by decide) (by decide +kernel) (by decide)⟩

private def s2754 : PLift (exactAt 2754 = (402,513327)) :=
  ⟨wheelJump (n:=2753) 1 0 2753 2645 s2753.down (by decide) (by decide +kernel) (by decide)⟩

private def s2767 : PLift (exactAt 2767 = (402,513327)) :=
  ⟨wheelJump (n:=2754) 13 1295 1 0 s2754.down (by decide) (by decide +kernel) (by decide)⟩

private def s2768 : PLift (exactAt 2768 = (403,516094)) :=
  ⟨wheelJump (n:=2767) 1 0 2767 98 s2767.down (by decide) (by decide +kernel) (by decide)⟩

private def s2777 : PLift (exactAt 2777 = (403,516094)) :=
  ⟨wheelJump (n:=2768) 9 5896 1 0 s2768.down (by decide) (by decide +kernel) (by decide)⟩

private def s2789 : PLift (exactAt 2789 = (404,518871)) :=
  ⟨wheelJump (n:=2777) 12 1280 2777 418 s2777.down (by decide) (by decide +kernel) (by decide)⟩

private def s2791 : PLift (exactAt 2791 = (405,521660)) :=
  ⟨wheelJump (n:=2789) 2 0 2789 884 s2789.down (by decide) (by decide +kernel) (by decide)⟩

private def s2797 : PLift (exactAt 2797 = (406,524451)) :=
  ⟨wheelJump (n:=2791) 6 0 2791 356 s2791.down (by decide) (by decide +kernel) (by decide)⟩

private def s2798 : PLift (exactAt 2798 = (407,527248)) :=
  ⟨wheelJump (n:=2797) 1 0 2797 2610 s2797.down (by decide) (by decide +kernel) (by decide)⟩

private def s2801 : PLift (exactAt 2801 = (407,527248)) :=
  ⟨wheelJump (n:=2798) 3 0 1 0 s2798.down (by decide) (by decide +kernel) (by decide)⟩

private def s2803 : PLift (exactAt 2803 = (408,530049)) :=
  ⟨wheelJump (n:=2801) 2 0 2801 1125 s2801.down (by decide) (by decide +kernel) (by decide)⟩

private def s2819 : PLift (exactAt 2819 = (409,532852)) :=
  ⟨wheelJump (n:=2803) 16 924160 2803 2078 s2803.down (by decide) (by decide +kernel) (by decide)⟩

private def s2820 : PLift (exactAt 2820 = (410,535671)) :=
  ⟨wheelJump (n:=2819) 1 0 2819 1403 s2819.down (by decide) (by decide +kernel) (by decide)⟩

private def s2833 : PLift (exactAt 2833 = (410,535671)) :=
  ⟨wheelJump (n:=2820) 13 2309 1 0 s2820.down (by decide) (by decide +kernel) (by decide)⟩

private def s2837 : PLift (exactAt 2837 = (411,538504)) :=
  ⟨wheelJump (n:=2833) 4 0 2833 433 s2833.down (by decide) (by decide +kernel) (by decide)⟩

private def s2843 : PLift (exactAt 2843 = (412,541341)) :=
  ⟨wheelJump (n:=2837) 6 2048 2837 2456 s2837.down (by decide) (by decide +kernel) (by decide)⟩

private def s2851 : PLift (exactAt 2851 = (413,544184)) :=
  ⟨wheelJump (n:=2843) 8 0 2843 1012 s2843.down (by decide) (by decide +kernel) (by decide)⟩

private def s2857 : PLift (exactAt 2857 = (414,547035)) :=
  ⟨wheelJump (n:=2851) 6 0 2851 2600 s2851.down (by decide) (by decide +kernel) (by decide)⟩

private def s2861 : PLift (exactAt 2861 = (415,549892)) :=
  ⟨wheelJump (n:=2857) 4 0 2857 1597 s2857.down (by decide) (by decide +kernel) (by decide)⟩

private def s2879 : PLift (exactAt 2879 = (416,552753)) :=
  ⟨wheelJump (n:=2861) 18 101259008 2861 1736 s2861.down (by decide) (by decide +kernel) (by decide)⟩

private def s2887 : PLift (exactAt 2887 = (417,555632)) :=
  ⟨wheelJump (n:=2879) 8 5376 2879 871 s2879.down (by decide) (by decide +kernel) (by decide)⟩

private def s2897 : PLift (exactAt 2897 = (418,558519)) :=
  ⟨wheelJump (n:=2887) 10 1280 2887 643 s2887.down (by decide) (by decide +kernel) (by decide)⟩

private def s2903 : PLift (exactAt 2903 = (419,561416)) :=
  ⟨wheelJump (n:=2897) 6 1536 2897 2804 s2897.down (by decide) (by decide +kernel) (by decide)⟩

private def s2909 : PLift (exactAt 2909 = (420,564319)) :=
  ⟨wheelJump (n:=2903) 6 0 2903 80 s2903.down (by decide) (by decide +kernel) (by decide)⟩

private def s2917 : PLift (exactAt 2917 = (421,567228)) :=
  ⟨wheelJump (n:=2909) 8 5120 2909 2478 s2909.down (by decide) (by decide +kernel) (by decide)⟩

private def s2918 : PLift (exactAt 2918 = (422,570145)) :=
  ⟨wheelJump (n:=2917) 1 0 2917 396 s2917.down (by decide) (by decide +kernel) (by decide)⟩

private def s2927 : PLift (exactAt 2927 = (422,570145)) :=
  ⟨wheelJump (n:=2918) 9 4619 1 0 s2918.down (by decide) (by decide +kernel) (by decide)⟩

private def s2939 : PLift (exactAt 2939 = (423,573072)) :=
  ⟨wheelJump (n:=2927) 12 3584 2927 1299 s2927.down (by decide) (by decide +kernel) (by decide)⟩

private def s2940 : PLift (exactAt 2940 = (424,576011)) :=
  ⟨wheelJump (n:=2939) 1 0 2939 526 s2939.down (by decide) (by decide +kernel) (by decide)⟩

private def s2953 : PLift (exactAt 2953 = (424,576011)) :=
  ⟨wheelJump (n:=2940) 13 1544 1 0 s2940.down (by decide) (by decide +kernel) (by decide)⟩

private def s2957 : PLift (exactAt 2957 = (425,578964)) :=
  ⟨wheelJump (n:=2953) 4 0 2953 2406 s2953.down (by decide) (by decide +kernel) (by decide)⟩

private def s2963 : PLift (exactAt 2963 = (426,581921)) :=
  ⟨wheelJump (n:=2957) 6 1280 2957 1640 s2957.down (by decide) (by decide +kernel) (by decide)⟩

private def s2969 : PLift (exactAt 2969 = (427,584884)) :=
  ⟨wheelJump (n:=2963) 6 0 2963 133 s2963.down (by decide) (by decide +kernel) (by decide)⟩

private def s2971 : PLift (exactAt 2971 = (428,587853)) :=
  ⟨wheelJump (n:=2969) 2 0 2969 884 s2969.down (by decide) (by decide +kernel) (by decide)⟩

private def s2999 : PLift (exactAt 2999 = (429,590824)) :=
  ⟨wheelJump (n:=2971) 28 22050513421824 2971 2091 s2971.down (by decide) (by decide +kernel) (by decide)⟩

private def s3000 : PLift (exactAt 3000 = (430,593823)) :=
  ⟨wheelJump (n:=2999) 1 0 2999 150 s2999.down (by decide) (by decide +kernel) (by decide)⟩

private def s3001 : PLift (exactAt 3001 = (430,593823)) :=
  ⟨wheelJump (n:=3000) 1 0 1 0 s3000.down (by decide) (by decide +kernel) (by decide)⟩

private def s3002 : PLift (exactAt 3002 = (431,596824)) :=
  ⟨wheelJump (n:=3001) 1 0 3001 1781 s3001.down (by decide) (by decide +kernel) (by decide)⟩

private def s3011 : PLift (exactAt 3011 = (431,596824)) :=
  ⟨wheelJump (n:=3002) 9 15 1 0 s3002.down (by decide) (by decide +kernel) (by decide)⟩

private def s3019 : PLift (exactAt 3019 = (432,599835)) :=
  ⟨wheelJump (n:=3011) 8 2816 3011 2918 s3011.down (by decide) (by decide +kernel) (by decide)⟩

private def s3023 : PLift (exactAt 3023 = (433,602854)) :=
  ⟨wheelJump (n:=3019) 4 0 3019 494 s3019.down (by decide) (by decide +kernel) (by decide)⟩

private def s3037 : PLift (exactAt 3037 = (434,605877)) :=
  ⟨wheelJump (n:=3023) 14 1536 3023 1712 s3023.down (by decide) (by decide +kernel) (by decide)⟩

private def s3041 : PLift (exactAt 3041 = (435,608914)) :=
  ⟨wheelJump (n:=3037) 4 0 3037 404 s3037.down (by decide) (by decide +kernel) (by decide)⟩

private def s3049 : PLift (exactAt 3049 = (436,611955)) :=
  ⟨wheelJump (n:=3041) 8 329728 3041 2711 s3041.down (by decide) (by decide +kernel) (by decide)⟩

private def s3056 : PLift (exactAt 3056 = (437,615004)) :=
  ⟨wheelJump (n:=3049) 7 5376 3049 985 s3049.down (by decide) (by decide +kernel) (by decide)⟩

private def s3061 : PLift (exactAt 3061 = (437,615004)) :=
  ⟨wheelJump (n:=3056) 5 0 1 0 s3056.down (by decide) (by decide +kernel) (by decide)⟩

private def s3067 : PLift (exactAt 3067 = (438,618065)) :=
  ⟨wheelJump (n:=3061) 6 0 3061 293 s3061.down (by decide) (by decide +kernel) (by decide)⟩

private def s3079 : PLift (exactAt 3079 = (439,621132)) :=
  ⟨wheelJump (n:=3067) 12 528896 3067 1754 s3067.down (by decide) (by decide +kernel) (by decide)⟩

private def s3083 : PLift (exactAt 3083 = (440,624211)) :=
  ⟨wheelJump (n:=3079) 4 0 3079 696 s3079.down (by decide) (by decide +kernel) (by decide)⟩

private def s3089 : PLift (exactAt 3089 = (441,627294)) :=
  ⟨wheelJump (n:=3083) 6 0 3083 530 s3083.down (by decide) (by decide +kernel) (by decide)⟩

private def s3109 : PLift (exactAt 3109 = (442,630383)) :=
  ⟨wheelJump (n:=3089) 20 26005275904 3089 2863 s3089.down (by decide) (by decide +kernel) (by decide)⟩

private def s3119 : PLift (exactAt 3119 = (443,633492)) :=
  ⟨wheelJump (n:=3109) 10 1280 3109 3061 s3109.down (by decide) (by decide +kernel) (by decide)⟩

private def s3121 : PLift (exactAt 3121 = (444,636611)) :=
  ⟨wheelJump (n:=3119) 2 0 3119 3031 s3119.down (by decide) (by decide +kernel) (by decide)⟩

private def s3122 : PLift (exactAt 3122 = (445,639732)) :=
  ⟨wheelJump (n:=3121) 1 0 3121 2287 s3121.down (by decide) (by decide +kernel) (by decide)⟩

private def s3137 : PLift (exactAt 3137 = (445,639732)) :=
  ⟨wheelJump (n:=3122) 15 397082 1 0 s3122.down (by decide) (by decide +kernel) (by decide)⟩

private def s3163 : PLift (exactAt 3163 = (446,642869)) :=
  ⟨wheelJump (n:=3137) 26 60315604224 3137 300 s3137.down (by decide) (by decide +kernel) (by decide)⟩

private def s3167 : PLift (exactAt 3167 = (447,646032)) :=
  ⟨wheelJump (n:=3163) 4 0 3163 1708 s3163.down (by decide) (by decide +kernel) (by decide)⟩

private def s3168 : PLift (exactAt 3168 = (448,649199)) :=
  ⟨wheelJump (n:=3167) 1 0 3167 2625 s3167.down (by decide) (by decide +kernel) (by decide)⟩

private def s3169 : PLift (exactAt 3169 = (448,649199)) :=
  ⟨wheelJump (n:=3168) 1 0 1 0 s3168.down (by decide) (by decide +kernel) (by decide)⟩

private def s3181 : PLift (exactAt 3181 = (449,652368)) :=
  ⟨wheelJump (n:=3169) 12 329984 3169 1259 s3169.down (by decide) (by decide +kernel) (by decide)⟩

private def s3187 : PLift (exactAt 3187 = (450,655549)) :=
  ⟨wheelJump (n:=3181) 6 0 3181 2290 s3181.down (by decide) (by decide +kernel) (by decide)⟩

private def s3188 : PLift (exactAt 3188 = (451,658736)) :=
  ⟨wheelJump (n:=3187) 1 0 3187 1322 s3187.down (by decide) (by decide +kernel) (by decide)⟩

private def s3191 : PLift (exactAt 3191 = (451,658736)) :=
  ⟨wheelJump (n:=3188) 3 0 1 0 s3188.down (by decide) (by decide +kernel) (by decide)⟩

private def s3203 : PLift (exactAt 3203 = (452,661927)) :=
  ⟨wheelJump (n:=3191) 12 724736 3191 979 s3191.down (by decide) (by decide +kernel) (by decide)⟩

private def s3209 : PLift (exactAt 3209 = (453,665130)) :=
  ⟨wheelJump (n:=3203) 6 0 3203 1921 s3203.down (by decide) (by decide +kernel) (by decide)⟩

private def s3210 : PLift (exactAt 3210 = (454,668339)) :=
  ⟨wheelJump (n:=3209) 1 0 3209 1152 s3209.down (by decide) (by decide +kernel) (by decide)⟩

private def s3217 : PLift (exactAt 3217 = (454,668339)) :=
  ⟨wheelJump (n:=3210) 7 6 1 0 s3210.down (by decide) (by decide +kernel) (by decide)⟩

private def s3218 : PLift (exactAt 3218 = (455,671556)) :=
  ⟨wheelJump (n:=3217) 1 0 3217 3125 s3217.down (by decide) (by decide +kernel) (by decide)⟩

private def s3221 : PLift (exactAt 3221 = (455,671556)) :=
  ⟨wheelJump (n:=3218) 3 0 1 0 s3218.down (by decide) (by decide +kernel) (by decide)⟩

private def s3229 : PLift (exactAt 3229 = (456,674777)) :=
  ⟨wheelJump (n:=3221) 8 1280 3221 929 s3221.down (by decide) (by decide +kernel) (by decide)⟩

private def s3251 : PLift (exactAt 3251 = (457,678006)) :=
  ⟨wheelJump (n:=3229) 22 135535104 3229 177 s3229.down (by decide) (by decide +kernel) (by decide)⟩

private def s3253 : PLift (exactAt 3253 = (458,681257)) :=
  ⟨wheelJump (n:=3251) 2 0 3251 1328 s3251.down (by decide) (by decide +kernel) (by decide)⟩

private def s3257 : PLift (exactAt 3257 = (459,684510)) :=
  ⟨wheelJump (n:=3253) 4 0 3253 2894 s3253.down (by decide) (by decide +kernel) (by decide)⟩

private def s3259 : PLift (exactAt 3259 = (460,687767)) :=
  ⟨wheelJump (n:=3257) 2 0 3257 2986 s3257.down (by decide) (by decide +kernel) (by decide)⟩

private def s3271 : PLift (exactAt 3271 = (461,691026)) :=
  ⟨wheelJump (n:=3259) 12 1536 3259 1373 s3259.down (by decide) (by decide +kernel) (by decide)⟩

private def s3299 : PLift (exactAt 3299 = (462,694297)) :=
  ⟨wheelJump (n:=3271) 28 19812835659264 3271 2047 s3271.down (by decide) (by decide +kernel) (by decide)⟩

private def s3300 : PLift (exactAt 3300 = (463,697596)) :=
  ⟨wheelJump (n:=3299) 1 0 3299 556 s3299.down (by decide) (by decide +kernel) (by decide)⟩

private def s3301 : PLift (exactAt 3301 = (463,697596)) :=
  ⟨wheelJump (n:=3300) 1 0 1 0 s3300.down (by decide) (by decide +kernel) (by decide)⟩

private def s3307 : PLift (exactAt 3307 = (464,700897)) :=
  ⟨wheelJump (n:=3301) 6 0 3301 1773 s3301.down (by decide) (by decide +kernel) (by decide)⟩

private def s3313 : PLift (exactAt 3313 = (465,704204)) :=
  ⟨wheelJump (n:=3307) 6 0 3307 782 s3307.down (by decide) (by decide +kernel) (by decide)⟩

private def s3314 : PLift (exactAt 3314 = (466,707517)) :=
  ⟨wheelJump (n:=3313) 1 0 3313 3120 s3313.down (by decide) (by decide +kernel) (by decide)⟩

private def s3319 : PLift (exactAt 3319 = (466,707517)) :=
  ⟨wheelJump (n:=3314) 5 15 1 0 s3314.down (by decide) (by decide +kernel) (by decide)⟩

private def s3323 : PLift (exactAt 3323 = (467,710836)) :=
  ⟨wheelJump (n:=3319) 4 0 3319 2329 s3319.down (by decide) (by decide +kernel) (by decide)⟩

private def s3329 : PLift (exactAt 3329 = (468,714159)) :=
  ⟨wheelJump (n:=3323) 6 0 3323 1648 s3323.down (by decide) (by decide +kernel) (by decide)⟩

private def s3331 : PLift (exactAt 3331 = (469,717488)) :=
  ⟨wheelJump (n:=3329) 2 0 3329 2312 s3329.down (by decide) (by decide +kernel) (by decide)⟩

private def s3343 : PLift (exactAt 3343 = (470,720819)) :=
  ⟨wheelJump (n:=3331) 12 399104 3331 2039 s3331.down (by decide) (by decide +kernel) (by decide)⟩

private def s3347 : PLift (exactAt 3347 = (471,724162)) :=
  ⟨wheelJump (n:=3343) 4 0 3343 2037 s3343.down (by decide) (by decide +kernel) (by decide)⟩

private def s3348 : PLift (exactAt 3348 = (472,727509)) :=
  ⟨wheelJump (n:=3347) 1 0 3347 395 s3347.down (by decide) (by decide +kernel) (by decide)⟩

private def s3359 : PLift (exactAt 3359 = (472,727509)) :=
  ⟨wheelJump (n:=3348) 11 8 1 0 s3348.down (by decide) (by decide +kernel) (by decide)⟩

private def s3360 : PLift (exactAt 3360 = (473,730868)) :=
  ⟨wheelJump (n:=3359) 1 0 3359 2779 s3359.down (by decide) (by decide +kernel) (by decide)⟩

private def s3361 : PLift (exactAt 3361 = (473,730868)) :=
  ⟨wheelJump (n:=3360) 1 0 1 0 s3360.down (by decide) (by decide +kernel) (by decide)⟩

private def s3362 : PLift (exactAt 3362 = (474,734229)) :=
  ⟨wheelJump (n:=3361) 1 0 3361 2939 s3361.down (by decide) (by decide +kernel) (by decide)⟩

private def s3371 : PLift (exactAt 3371 = (474,734229)) :=
  ⟨wheelJump (n:=3362) 9 0 1 0 s3362.down (by decide) (by decide +kernel) (by decide)⟩

private def s3373 : PLift (exactAt 3373 = (475,737600)) :=
  ⟨wheelJump (n:=3371) 2 0 3371 2800 s3371.down (by decide) (by decide +kernel) (by decide)⟩

private def s3389 : PLift (exactAt 3389 = (476,740973)) :=
  ⟨wheelJump (n:=3373) 16 135202048 3373 1892 s3373.down (by decide) (by decide +kernel) (by decide)⟩

private def s3391 : PLift (exactAt 3391 = (477,744362)) :=
  ⟨wheelJump (n:=3389) 2 0 3389 16 s3389.down (by decide) (by decide +kernel) (by decide)⟩

private def s3407 : PLift (exactAt 3407 = (478,747753)) :=
  ⟨wheelJump (n:=3391) 16 336139520 3391 2124 s3391.down (by decide) (by decide +kernel) (by decide)⟩

private def s3413 : PLift (exactAt 3413 = (479,751160)) :=
  ⟨wheelJump (n:=3407) 6 0 3407 1195 s3407.down (by decide) (by decide +kernel) (by decide)⟩

private def s3433 : PLift (exactAt 3433 = (480,754573)) :=
  ⟨wheelJump (n:=3413) 20 98969126400 3413 882 s3413.down (by decide) (by decide +kernel) (by decide)⟩

private def s3438 : PLift (exactAt 3438 = (481,758006)) :=
  ⟨wheelJump (n:=3433) 5 0 3433 1267 s3433.down (by decide) (by decide +kernel) (by decide)⟩

private def s3449 : PLift (exactAt 3449 = (481,758006)) :=
  ⟨wheelJump (n:=3438) 11 1289 1 0 s3438.down (by decide) (by decide +kernel) (by decide)⟩

private def s3450 : PLift (exactAt 3450 = (482,761455)) :=
  ⟨wheelJump (n:=3449) 1 0 3449 60 s3449.down (by decide) (by decide +kernel) (by decide)⟩

private def s3457 : PLift (exactAt 3457 = (482,761455)) :=
  ⟨wheelJump (n:=3450) 7 0 1 0 s3450.down (by decide) (by decide +kernel) (by decide)⟩

private def s3461 : PLift (exactAt 3461 = (483,764912)) :=
  ⟨wheelJump (n:=3457) 4 0 3457 588 s3457.down (by decide) (by decide +kernel) (by decide)⟩

private def s3463 : PLift (exactAt 3463 = (484,768373)) :=
  ⟨wheelJump (n:=3461) 2 0 3461 710 s3461.down (by decide) (by decide +kernel) (by decide)⟩

private def s3467 : PLift (exactAt 3467 = (485,771836)) :=
  ⟨wheelJump (n:=3463) 4 0 3463 2609 s3463.down (by decide) (by decide +kernel) (by decide)⟩

private def s3469 : PLift (exactAt 3469 = (486,775303)) :=
  ⟨wheelJump (n:=3467) 2 0 3467 3011 s3467.down (by decide) (by decide +kernel) (by decide)⟩

private def s3491 : PLift (exactAt 3491 = (487,778772)) :=
  ⟨wheelJump (n:=3469) 22 85789440 3469 1607 s3469.down (by decide) (by decide +kernel) (by decide)⟩

private def s3499 : PLift (exactAt 3499 = (488,782263)) :=
  ⟨wheelJump (n:=3491) 8 1536 3491 972 s3491.down (by decide) (by decide +kernel) (by decide)⟩

private def s3511 : PLift (exactAt 3511 = (489,785762)) :=
  ⟨wheelJump (n:=3499) 12 331520 3499 2333 s3499.down (by decide) (by decide +kernel) (by decide)⟩

private def s3517 : PLift (exactAt 3517 = (490,789273)) :=
  ⟨wheelJump (n:=3511) 6 0 3511 1511 s3511.down (by decide) (by decide +kernel) (by decide)⟩

private def s3527 : PLift (exactAt 3527 = (491,792790)) :=
  ⟨wheelJump (n:=3517) 10 1536 3517 83 s3517.down (by decide) (by decide +kernel) (by decide)⟩

private def s3529 : PLift (exactAt 3529 = (492,796317)) :=
  ⟨wheelJump (n:=3527) 2 0 3527 2695 s3527.down (by decide) (by decide +kernel) (by decide)⟩

private def s3533 : PLift (exactAt 3533 = (493,799846)) :=
  ⟨wheelJump (n:=3529) 4 0 3529 2605 s3529.down (by decide) (by decide +kernel) (by decide)⟩

private def s3539 : PLift (exactAt 3539 = (494,803379)) :=
  ⟨wheelJump (n:=3533) 6 0 3533 1182 s3533.down (by decide) (by decide +kernel) (by decide)⟩

private def s3541 : PLift (exactAt 3541 = (495,806918)) :=
  ⟨wheelJump (n:=3539) 2 0 3539 249 s3539.down (by decide) (by decide +kernel) (by decide)⟩

private def s3542 : PLift (exactAt 3542 = (496,810459)) :=
  ⟨wheelJump (n:=3541) 1 0 3541 3264 s3541.down (by decide) (by decide +kernel) (by decide)⟩

private def s3547 : PLift (exactAt 3547 = (496,810459)) :=
  ⟨wheelJump (n:=3542) 5 0 1 0 s3542.down (by decide) (by decide +kernel) (by decide)⟩

private def s3548 : PLift (exactAt 3548 = (497,814006)) :=
  ⟨wheelJump (n:=3547) 1 0 3547 3402 s3547.down (by decide) (by decide +kernel) (by decide)⟩

private def s3557 : PLift (exactAt 3557 = (497,814006)) :=
  ⟨wheelJump (n:=3548) 9 1306 1 0 s3548.down (by decide) (by decide +kernel) (by decide)⟩

private def s3559 : PLift (exactAt 3559 = (498,817563)) :=
  ⟨wheelJump (n:=3557) 2 0 3557 353 s3557.down (by decide) (by decide +kernel) (by decide)⟩

private def s3571 : PLift (exactAt 3571 = (499,821122)) :=
  ⟨wheelJump (n:=3559) 12 5376 3559 1312 s3559.down (by decide) (by decide +kernel) (by decide)⟩

private def s3572 : PLift (exactAt 3572 = (500,824693)) :=
  ⟨wheelJump (n:=3571) 1 0 3571 644 s3571.down (by decide) (by decide +kernel) (by decide)⟩

private def s3582 : PLift (exactAt 3582 = (501,828274)) :=
  ⟨wheelJump (n:=3572) 10 0 3581 128 s3572.down (by decide) (by decide +kernel) (by decide)⟩

private def s3614 : PLift (exactAt 3614 = (505,842670)) :=
  ⟨wheelJump (n:=3582) 32 792640256042207232 167771477516429 15031396778956 s3582.down (by decide) (by decide +kernel) (by decide)⟩

private def s3644 : PLift (exactAt 3644 = (510,860821)) :=
  ⟨wheelJump (n:=3614) 30 5497558728704 630442618247368111 125704408500522542 s3614.down (by decide) (by decide +kernel) (by decide)⟩

private def s3660 : PLift (exactAt 3660 = (511,864480)) :=
  ⟨wheelJump (n:=3644) 16 1556 3659 2984 s3644.down (by decide) (by decide +kernel) (by decide)⟩

private def s3710 : PLift (exactAt 3710 = (518,890299)) :=
  ⟨wheelJump (n:=3660) 50 23611832429767158661129 9286848417050970455155313 8582409053733720586403806 s3660.down (by decide) (by decide +kernel) (by decide)⟩

private def s3720 : PLift (exactAt 3720 = (519,894018)) :=
  ⟨wheelJump (n:=3710) 10 23 3719 2850 s3710.down (by decide) (by decide +kernel) (by decide)⟩

private def s3734 : PLift (exactAt 3734 = (521,901478)) :=
  ⟨wheelJump (n:=3720) 14 30 13912891 2109 s3720.down (by decide) (by decide +kernel) (by decide)⟩

private def s3798 : PLift (exactAt 3798 = (528,927883)) :=
  ⟨wheelJump (n:=3734) 64 636610665204380310430590500882 10866279908400929254658203 1299791827191980745661748 s3734.down (by decide) (by decide +kernel) (by decide)⟩

private def s3820 : PLift (exactAt 3820 = (529,931686)) :=
  ⟨wheelJump (n:=3798) 22 21777219598 3803 3613 s3798.down (by decide) (by decide +kernel) (by decide)⟩

private def s3908 : PLift (exactAt 3908 = (540,974131)) :=
  ⟨wheelJump (n:=3820) 88 513614045854987881277311921319274279372914688 2822671739742406616081678813784905219987 951815842659221520682184045801233069385 s3820.down (by decide) (by decide +kernel) (by decide)⟩

private def s3930 : PLift (exactAt 3930 = (545,993730)) :=
  ⟨wheelJump (n:=3908) 22 0 925373349794152951 150565556542840868 s3908.down (by decide) (by decide +kernel) (by decide)⟩

private def s3990 : PLift (exactAt 3990 = (550,1013507)) :=
  ⟨wheelJump (n:=3930) 60 877716436427223193269347290880 968106607058529013 765463890873765718 s3930.down (by decide) (by decide +kernel) (by decide)⟩

private def s4020 : PLift (exactAt 4020 = (555,1033550)) :=
  ⟨wheelJump (n:=3990) 30 38654705670 1035048379713321187 274085047651902583 s3990.down (by decide) (by decide +kernel) (by decide)⟩

private def s4028 : PLift (exactAt 4028 = (557,1041598)) :=
  ⟨wheelJump (n:=4020) 8 0 16192567 3968711 s4020.down (by decide) (by decide +kernel) (by decide)⟩

private def s4052 : PLift (exactAt 4052 = (559,1049698)) :=
  ⟨wheelJump (n:=4028) 24 100995598 16402499 1431266 s4028.down (by decide) (by decide +kernel) (by decide)⟩

private def s4094 : PLift (exactAt 4094 = (564,1070091)) :=
  ⟨wheelJump (n:=4052) 42 8444249402511104 1128611177877344897 163777004693015619 s4052.down (by decide) (by decide +kernel) (by decide)⟩

private def s4202 : PLift (exactAt 4202 = (575,1115676)) :=
  ⟨wheelJump (n:=4094) 108 149906981563144152007633521965411493463563344760858279944 6188902078844973150221816848590528496207 2106314831792553243923202912026114734470 s4094.down (by decide) (by decide +kernel) (by decide)⟩

private def s4298 : PLift (exactAt 4298 = (590,1179453)) :=
  ⟨wheelJump (n:=4202) 96 435561471197176119645628468494503805715712 2682050050432567225676591316365334729622410151028989079 2558880331302226792194532361719096225482485327495797195 s4202.down (by decide) (by decide +kernel) (by decide)⟩

private def s4350 : PLift (exactAt 4350 = (594,1196805)) :=
  ⟨wheelJump (n:=4298) 52 25387444373650465877722629 354124011417889 11650360028745 s4298.down (by decide) (by decide +kernel) (by decide)⟩

private def s4508 : PLift (exactAt 4508 = (611,1272162)) :=
  ⟨wheelJump (n:=4350) 158 37946572940263328868398029918403483126066280669949843747102533596313071796692713481 98422044742535364676474489672728588496962824574008726410227037 73900962823818060131637620837134236475891301829604827520818182 s4350.down (by decide) (by decide +kernel) (by decide)⟩

private def s4520 : PLift (exactAt 4520 = (614,1285711)) :=
  ⟨wheelJump (n:=4508) 12 6 92120813699 84146749021 s4508.down (by decide) (by decide +kernel) (by decide)⟩

private def s4584 : PLift (exactAt 4584 = (620,1313041)) :=
  ⟨wheelJump (n:=4520) 64 716467469144632016443963476736 8931171313423355952149 6234420990073801957934 s4520.down (by decide) (by decide +kernel) (by decide)⟩

private def s4664 : PLift (exactAt 4664 = (631,1363992)) :=
  ⟨wheelJump (n:=4584) 80 2526256292021047176954222392560460819857414 21052148803475352335096743196491983937841 503740944528408835313870923656395355385 s4584.down (by decide) (by decide +kernel) (by decide)⟩

private def s4722 : PLift (exactAt 4722 = (636,1387459)) :=
  ⟨wheelJump (n:=4664) 58 31469851540568948693008390 2277315690161244011 1482130191803908270 s4664.down (by decide) (by decide +kernel) (by decide)⟩

private def s4814 : PLift (exactAt 4814 = (648,1444719)) :=
  ⟨wheelJump (n:=4722) 92 11720558052501342543886337495238883703060107890176 139296078827880650058378937423745334419792621 24030199111899407758939775744449881120135252 s4722.down (by decide) (by decide +kernel) (by decide)⟩

private def s4862 : PLift (exactAt 4862 = (651,1459228)) :=
  ⟨wheelJump (n:=4814) 48 99373047752679110286848 113119976147 94066987606 s4814.down (by decide) (by decide +kernel) (by decide)⟩

private def s4904 : PLift (exactAt 4904 = (655,1478768)) :=
  ⟨wheelJump (n:=4862) 42 112779423382243704847 569446352739989 316676561967494 s4862.down (by decide) (by decide +kernel) (by decide)⟩

private def s4952 : PLift (exactAt 4952 = (662,1513291)) :=
  ⟨wheelJump (n:=4904) 48 360287970290305024 70968011508393211750468453 19927257767561354887202973 s4904.down (by decide) (by decide +kernel) (by decide)⟩

private def s4958 : PLift (exactAt 4958 = (663,1518248)) :=
  ⟨wheelJump (n:=4952) 6 0 4957 2348 s4952.down (by decide) (by decide +kernel) (by decide)⟩

private def s4966 : PLift (exactAt 4966 = (663,1518248)) :=
  ⟨wheelJump (n:=4958) 8 5 1 0 s4958.down (by decide) (by decide +kernel) (by decide)⟩

private def s4988 : PLift (exactAt 4988 = (667,1538144)) :=
  ⟨wheelJump (n:=4966) 22 34460401664 612098033439073 593489393814793 s4966.down (by decide) (by decide +kernel) (by decide)⟩

private def s5022 : PLift (exactAt 5022 = (673,1568180)) :=
  ⟨wheelJump (n:=4988) 34 3940649673951488 15737685475540952823659 13959371062001421110305 s4988.down (by decide) (by decide +kernel) (by decide)⟩

private def s5190 : PLift (exactAt 5190 = (691,1660142)) :=
  ⟨wheelJump (n:=5022) 168 17406427102600650265960250916939105291907078799513988185921225972713282877260891887699200 5619422522187254107357098630853034673701585834442256124119328510969 3028925848578098311773714878636495548669665168157997731431927365076 s5022.down (by decide) (by decide +kernel) (by decide)⟩

private def s5232 : PLift (exactAt 5232 = (695,1681006)) :=
  ⟨wheelJump (n:=5190) 42 794891931636531214 740191842268601 346937183121033 s5190.down (by decide) (by decide +kernel) (by decide)⟩

private def s5348 : PLift (exactAt 5348 = (707,1744482)) :=
  ⟨wheelJump (n:=5232) 116 56497363745173855084865315124629423754878901330202524516352 479766335186639150920398167665335740462137969 247374565560790425656858343606303080633416611 s5232.down (by decide) (by decide +kernel) (by decide)⟩

private def s5408 : PLift (exactAt 5408 = (713,1776800)) :=
  ⟨wheelJump (n:=5348) 60 396140850350256106254513805824 24419964929517124949753 18339581712916068874568 s5348.down (by decide) (by decide +kernel) (by decide)⟩

private def s5438 : PLift (exactAt 5438 = (718,1803917)) :=
  ⟨wheelJump (n:=5408) 30 128932904960 4691969166706384853 3636487512542712594 s5408.down (by decide) (by decide +kernel) (by decide)⟩

private def s5652 : PLift (exactAt 5652 = (743,1942404)) :=
  ⟨wheelJump (n:=5438) 214 192870019153632202796980993376241558691931759442333181356099408523753429158442390053049808312052703423758336 3854579203659960198465700859445176579641242599877337229103106301241402652304789933140987112227 693856222620694448108887153795082688886970196053844742937699677534271551422644741594076134065 s5438.down (by decide) (by decide +kernel) (by decide)⟩

private def s5730 : PLift (exactAt 5730 = (753,1999236)) :=
  ⟨wheelJump (n:=5652) 78 706766548787420601254618197675554870657024 35147746233245322824146090157265015347 6408158999021482253687983258888134893 s5652.down (by decide) (by decide +kernel) (by decide)⟩

private def s5738 : PLift (exactAt 5738 = (754,2004973)) :=
  ⟨wheelJump (n:=5730) 8 5 5737 5467 s5730.down (by decide) (by decide +kernel) (by decide)⟩

private def s5744 : PLift (exactAt 5744 = (756,2016457)) :=
  ⟨wheelJump (n:=5738) 6 0 32970563 24502837 s5738.down (by decide) (by decide +kernel) (by decide)⟩

private def s5802 : PLift (exactAt 5802 = (761,2045360)) :=
  ⟨wheelJump (n:=5744) 58 6044629105403650629829888 6454381412132929663 2874541652848131701 s5744.down (by decide) (by decide +kernel) (by decide)⟩

private def s5882 : PLift (exactAt 5882 = (775,2127224)) :=
  ⟨wheelJump (n:=5802) 80 25961484292674138577531320747954688 54633953681531429847449258401476779878184009659712999 25753495782690638885140640512369995815063138276814402 s5802.down (by decide) (by decide +kernel) (by decide)⟩

private def s5982 : PLift (exactAt 5982 = (782,2168747)) :=
  ⟨wheelJump (n:=5882) 100 30823579622532446115293152122108015043747629769493 258406587670072895104958597 113304548866601520952489118 s5882.down (by decide) (by decide +kernel) (by decide)⟩

private def s6068 : PLift (exactAt 6068 = (791,2223028)) :=
  ⟨wheelJump (n:=5982) 86 114639782907704443791804442810520157212508175 10558866756200726601818955369174317 5107873489731041969816351331849408 s5982.down (by decide) (by decide +kernel) (by decide)⟩

private def s6092 : PLift (exactAt 6092 = (795,2247360)) :=
  ⟨wheelJump (n:=6068) 24 1900550 1369209797354933 215850568835601 s6068.down (by decide) (by decide +kernel) (by decide)⟩

private def s6112 : PLift (exactAt 6112 = (796,2253461)) :=
  ⟨wheelJump (n:=6092) 20 336529408 6101 509 s6092.down (by decide) (by decide +kernel) (by decide)⟩

private def s6144 : PLift (exactAt 6144 = (801,2284102)) :=
  ⟨wheelJump (n:=6112) 32 2251799897574912 8642941459163335097 6440661061831977159 s6112.down (by decide) (by decide +kernel) (by decide)⟩

private def s6198 : PLift (exactAt 6198 = (805,2308786)) :=
  ⟨wheelJump (n:=6144) 54 6139280638968535444815877 1450159152299653 807951089252808 s6144.down (by decide) (by decide +kernel) (by decide)⟩

private def s6218 : PLift (exactAt 6218 = (809,2333616)) :=
  ⟨wheelJump (n:=6198) 20 0 1484792667397439 1157925446515871 s6198.down (by decide) (by decide +kernel) (by decide)⟩

private def s6258 : PLift (exactAt 6258 = (813,2358570)) :=
  ⟨wheelJump (n:=6218) 40 432388479725340160 1514663615524711 221930196140512 s6218.down (by decide) (by decide +kernel) (by decide)⟩

private def s6318 : PLift (exactAt 6318 = (822,2415165)) :=
  ⟨wheelJump (n:=6258) 60 2297616713079694936623019982853 15374578432409733731482286766714019 9330867927281898766162939168210586 s6258.down (by decide) (by decide +kernel) (by decide)⟩

private def s6380 : PLift (exactAt 6380 = (832,2478689)) :=
  ⟨wheelJump (n:=6318) 62 871509787657268010295366778915 106994423340616889201303943848119641451 4271435962410824036825110611383290873 s6318.down (by decide) (by decide +kernel) (by decide)⟩

private def s6494 : PLift (exactAt 6494 = (842,2543137)) :=
  ⟨wheelJump (n:=6380) 114 33745846050881441320665531412456516804781055119077850864418822 123604993541101182575121963818052375403 16129008102074957640968146800830057167 s6380.down (by decide) (by decide +kernel) (by decide)⟩

private def s6522 : PLift (exactAt 6522 = (843,2549658)) :=
  ⟨wheelJump (n:=6494) 28 134947108 6521 4298 s6494.down (by decide) (by decide +kernel) (by decide)⟩

private def s6552 : PLift (exactAt 6552 = (846,2569285)) :=
  ⟨wheelJump (n:=6522) 30 16518830104069 280024873013 214460427221 s6522.down (by decide) (by decide +kernel) (by decide)⟩

private def s6600 : PLift (exactAt 6600 = (853,2615298)) :=
  ⟨wheelJump (n:=6552) 48 42594540872511885682432 530238382955603083645471843 371947891693204076254013606 s6552.down (by decide) (by decide +kernel) (by decide)⟩

private def s6680 : PLift (exactAt 6680 = (861,2668486)) :=
  ⟨wheelJump (n:=6600) 80 1701562411213626133129877693482825942272 3817394521098294085237320474229 523015461283092820379856423849 s6600.down (by decide) (by decide +kernel) (by decide)⟩

private def s6692 : PLift (exactAt 6692 = (863,2681866)) :=
  ⟨wheelJump (n:=6680) 12 20 44756099 21961159 s6680.down (by decide) (by decide +kernel) (by decide)⟩

private def s6842 : PLift (exactAt 6842 = (881,2803792)) :=
  ⟨wheelJump (n:=6692) 150 243484075256063479436181490761871408099928269099877294916594718212114 900835199893451711370992737207484413863668094316903775655724449442133 385011420569188546465449880663612195044966059381383006697499234734339 s6692.down (by decide) (by decide +kernel) (by decide)⟩

private def s6876 : PLift (exactAt 6876 = (885,2831252)) :=
  ⟨wheelJump (n:=6842) 34 150996500 2221066763408309 1058573153581029 s6842.down (by decide) (by decide +kernel) (by decide)⟩

private def s6884 : PLift (exactAt 6884 = (886,2838135)) :=
  ⟨wheelJump (n:=6876) 8 6 6883 4481 s6876.down (by decide) (by decide +kernel) (by decide)⟩

private def s6984 : PLift (exactAt 6984 = (898,2921483)) :=
  ⟨wheelJump (n:=6884) 100 3367299772413122583004400492860843156654456703953187 12604453160041663884809590271771135719519632649 9484083935954187323047622470547279552577603158 s6884.down (by decide) (by decide +kernel) (by decide)⟩

private def s7014 : PLift (exactAt 7014 = (902,2949485)) :=
  ⟨wheelJump (n:=6984) 30 23188528431118 2401679729554351 1707006772771228 s6984.down (by decide) (by decide +kernel) (by decide)⟩

private def s7128 : PLift (exactAt 7128 = (913,3027278)) :=
  ⟨wheelJump (n:=7014) 114 50217295032816818162799786433263918151873940747813581684736 2212900742126724400823691169901433420311363 1920459693572918687743638128237100883884534 s7014.down (by decide) (by decide +kernel) (by decide)⟩

private def s7258 : PLift (exactAt 7258 = (928,3135333)) :=
  ⟨wheelJump (n:=7128) 130 526561496005401957975962075177457413634952013585558790074228933888 7298315263417334236404891494647550146612037377492266608537 6273850144096068271731738203559249227452584576808447967091 s7128.down (by decide) (by decide +kernel) (by decide)⟩

private def s7370 : PLift (exactAt 7370 = (938,3208583)) :=
  ⟨wheelJump (n:=7258) 112 163646770083707800114520011512766284367013967096315375846938 444682730227107669836390527259645353849 16653051035412340433789755068027314104 s7258.down (by decide) (by decide +kernel) (by decide)⟩

private def s7412 : PLift (exactAt 7412 = (940,3223387)) :=
  ⟨wheelJump (n:=7370) 42 277063137965036082980 54789523 47162178 s7370.down (by decide) (by decide +kernel) (by decide)⟩

private def s7482 : PLift (exactAt 7482 = (947,3275562)) :=
  ⟨wheelJump (n:=7412) 70 1190898318050791671949653578752 1278023268236752197207379741 410519294923297801251233914 s7412.down (by decide) (by decide +kernel) (by decide)⟩

private def s7640 : PLift (exactAt 7640 = (969,3441790)) :=
  ⟨wheelJump (n:=7482) 158 15587297442905450589202687567644757720598652010944266964025369264902657890600229863424 20991616324363820047535670410086301719506964205893811912021074078613834975429561573827 17052869375501458950319860911290375022851639278244345264221493737219057713724404958360 s7482.down (by decide) (by decide +kernel) (by decide)⟩

private def s7704 : PLift (exactAt 7704 = (978,3510885)) :=
  ⟨wheelJump (n:=7640) 64 6499185206248252108668534784 92645457760564342841887610428355471 48175631639152712186772176351190963 s7640.down (by decide) (by decide +kernel) (by decide)⟩

private def s7790 : PLift (exactAt 7790 = (986,3572851)) :=
  ⟨wheelJump (n:=7704) 86 135638945435844855051706696840764406947120390 12956674423456056670993308463627 3665269927458756779606061085191 s7704.down (by decide) (by decide +kernel) (by decide)⟩

private def s7794 : PLift (exactAt 7794 = (987,3580644)) :=
  ⟨wheelJump (n:=7790) 4 0 7793 1134 s7790.down (by decide) (by decide +kernel) (by decide)⟩

private def s7878 : PLift (exactAt 7878 = (995,3643424)) :=
  ⟨wheelJump (n:=7794) 84 2722331629347322396318849520855617244677 14382587791903326076196981365729 11635211998588758813093386300378 s7794.down (by decide) (by decide +kernel) (by decide)⟩

private def s7902 : PLift (exactAt 7902 = (998,3667087)) :=
  ⟨wheelJump (n:=7878) 24 436600832 490732350457 354344486866 s7878.down (by decide) (by decide +kernel) (by decide)⟩

private def s7938 : PLift (exactAt 7938 = (1003,3706710)) :=
  ⟨wheelJump (n:=7902) 36 188979873024 31252500769935674111 30149840024471399621 s7902.down (by decide) (by decide +kernel) (by decide)⟩

private def s8022 : PLift (exactAt 8022 = (1010,3762603)) :=
  ⟨wheelJump (n:=7938) 84 34253944659549797128879540432006044345572525576 2069177218136895552042514603 1953457124756361932884665991 s7938.down (by decide) (by decide +kernel) (by decide)⟩

private def s8082 : PLift (exactAt 8082 = (1015,3802904)) :=
  ⟨wheelJump (n:=8022) 60 6189723808270862815312349987 34019326059229635317 2080259868034582288 s8022.down (by decide) (by decide +kernel) (by decide)⟩

private def s8148 : PLift (exactAt 8148 = (1023,3867772)) :=
  ⟨wheelJump (n:=8082) 66 165356299367327575757761131053085 18685923563969915882982295388053 4534748571463015943615222326889 s8082.down (by decide) (by decide +kernel) (by decide)⟩

private def s8222 : PLift (exactAt 8222 = (1031,3933290)) :=
  ⟨wheelJump (n:=8148) 74 27914072349561767326503014847606951694 20237281016996894045256073301623 18196809431162760554936493912807 s8148.down (by decide) (by decide +kernel) (by decide)⟩

private def s8234 : PLift (exactAt 8234 = (1033,3949754)) :=
  ⟨wheelJump (n:=8222) 12 9 67765823 5774492 s8222.down (by decide) (by decide +kernel) (by decide)⟩

private def s8292 : PLift (exactAt 8292 = (1040,4007617)) :=
  ⟨wheelJump (n:=8234) 58 37778931868502268837888 2637013716715230975479849257 1975215326330698587651068868 s8234.down (by decide) (by decide +kernel) (by decide)⟩

private def s8312 : PLift (exactAt 8312 = (1043,4032518)) :=
  ⟨wheelJump (n:=8292) 20 152371200 571855151531 86656450924 s8292.down (by decide) (by decide +kernel) (by decide)⟩

private def s8364 : PLift (exactAt 8364 = (1047,4065880)) :=
  ⟨wheelJump (n:=8312) 52 7395226491184409943022080 4839094928656727 3213805415650722 s8312.down (by decide) (by decide +kernel) (by decide)⟩

private def s8388 : PLift (exactAt 8388 = (1050,4091013)) :=
  ⟨wheelJump (n:=8364) 24 176227878144 587988356731 335167030897 s8364.down (by decide) (by decide +kernel) (by decide)⟩

private def s8404 : PLift (exactAt 8404 = (1051,4099402)) :=
  ⟨wheelJump (n:=8388) 16 987648 8389 8127 s8388.down (by decide) (by decide +kernel) (by decide)⟩

private def s8444 : PLift (exactAt 8444 = (1056,4141547)) :=
  ⟨wheelJump (n:=8404) 40 203274472780995303174 42548009018493955909 10723258563903007381 s8404.down (by decide) (by decide +kernel) (by decide)⟩

private def s8528 : PLift (exactAt 8528 = (1063,4200984)) :=
  ⟨wheelJump (n:=8444) 84 171812687910299316897217209820325632 3181949090351043478893830219 1044390576763801805739150148 s8444.down (by decide) (by decide +kernel) (by decide)⟩

private def s8564 : PLift (exactAt 8564 = (1067,4235166)) :=
  ⟨wheelJump (n:=8528) 36 5919946697605129 5332718332066087 2979505088878739 s8528.down (by decide) (by decide +kernel) (by decide)⟩

private def s8748 : PLift (exactAt 8748 = (1091,4443158)) :=
  ⟨wheelJump (n:=8564) 184 636595112406983007650206221665064300975551692350296809534897528286778633088194172522857734 32200410779258347998370978144531572561613942784026728824432103730440143424330737982569099751821 1775382646664171576168735877595657934932486303886317249142108471509718340873451512868363970744 s8564.down (by decide) (by decide +kernel) (by decide)⟩

private def s8786 : PLift (exactAt 8786 = (1095,4478234)) :=
  ⟨wheelJump (n:=8748) 38 9305188381294598 5912872857041581 4089267507652823 s8748.down (by decide) (by decide +kernel) (by decide)⟩

private def s9014 : PLift (exactAt 9014 = (1121,4709822)) :=
  ⟨wheelJump (n:=8786) 228 1257778475870798650978899943916359372632192194630513519550017582760199961124933042725162586601968034442540309093637 4931353259749252703569969741825879724867055365241521865769995160685996935611532570583660564324897709839 1724548187153463751906971506517766036480290885381749002433070567585166926194826161653345504587509815894 s8786.down (by decide) (by decide +kernel) (by decide)⟩

private def s9068 : PLift (exactAt 9068 = (1127,4764110)) :=
  ⟨wheelJump (n:=9014) 54 7253647162948617725021731 548672403011008753634519 52820495285477928535530 s9014.down (by decide) (by decide +kernel) (by decide)⟩

private def s9152 : PLift (exactAt 9152 = (1134,4827961)) :=
  ⟨wheelJump (n:=9068) 84 1744287413059838624032031286697632614716695 5253885345268238725343772869 521332199604025016471189031 s9068.down (by decide) (by decide +kernel) (by decide)⟩

private def s9168 : PLift (exactAt 9168 = (1136,4846279)) :=
  ⟨wheelJump (n:=9152) 16 2883584 83887277 42730931 s9152.down (by decide) (by decide +kernel) (by decide)⟩

private def s9312 : PLift (exactAt 9312 = (1152,4994061)) :=
  ⟨wheelJump (n:=9168) 144 2331686869708535499373959796763811507158766952034746986212356430428463473688602 2805131973307844039431847665137985305924248397246548871164131099 1034683688225669247089874159353507834646400384762775263419361835 s9168.down (by decide) (by decide +kernel) (by decide)⟩

private def s9342 : PLift (exactAt 9342 = (1156,5031381)) :=
  ⟨wheelJump (n:=9312) 30 150994977 7577496192902929 2268567886204399 s9312.down (by decide) (by decide +kernel) (by decide)⟩

private def s9372 : PLift (exactAt 9372 = (1159,5059444)) :=
  ⟨wheelJump (n:=9342) 30 8817953736192 818535362297 271123799349 s9342.down (by decide) (by decide +kernel) (by decide)⟩

private def s9392 : PLift (exactAt 9392 = (1161,5078212)) :=
  ⟨wheelJump (n:=9372) 20 335882496 88059407 48848344 s9372.down (by decide) (by decide +kernel) (by decide)⟩

private def s9404 : PLift (exactAt 9404 = (1163,5097012)) :=
  ⟨wheelJump (n:=9392) 12 0 88359991 16050078 s9392.down (by decide) (by decide +kernel) (by decide)⟩

private def s9420 : PLift (exactAt 9420 = (1165,5115844)) :=
  ⟨wheelJump (n:=9404) 16 12299 88661047 85795544 s9404.down (by decide) (by decide +kernel) (by decide)⟩

private def s9550 : PLift (exactAt 9550 = (1182,5276987)) :=
  ⟨wheelJump (n:=9420) 130 9917822178651866452483529231500628460448083784842368021169408 40262372922604354155945937691774532492196605432688828879391664653159 33129958405431578348741293602090081684834841439070806781168289217251 s9420.down (by decide) (by decide +kernel) (by decide)⟩

private def s9614 : PLift (exactAt 9614 = (1186,5315339)) :=
  ⟨wheelJump (n:=9550) 64 121698821943288896236437033784320 8450978259003481 5316650981098526 s9550.down (by decide) (by decide +kernel) (by decide)⟩

private def s9740 : PLift (exactAt 9740 = (1201,5460448)) :=
  ⟨wheelJump (n:=9614) 126 1910019415033961480943555432447324689674569137536116665199435448349 608122023958700558827585314747604734719415232722177580825907 391717692174594925524437265124331277109292531418177666006061 s9614.down (by decide) (by decide +kernel) (by decide)⟩

private def s9818 : PLift (exactAt 9818 = (1211,5558266)) :=
  ⟨wheelJump (n:=9740) 78 41539974286809378748365482955702272 8020012356398252928751627302489022001717 279214419480096249798235961657205439888 s9740.down (by decide) (by decide +kernel) (by decide)⟩

private def s9834 : PLift (exactAt 9834 = (1213,5577928)) :=
  ⟨wheelJump (n:=9818) 16 3845 96648557 54850676 s9818.down (by decide) (by decide +kernel) (by decide)⟩

private def s9932 : PLift (exactAt 9932 = (1225,5696566)) :=
  ⟨wheelJump (n:=9834) 98 131552531487608657475477777589702876614066767360 871938976923417864126785500921077921788617724443 24715063527824201881662197246084050453215634049 s9834.down (by decide) (by decide +kernel) (by decide)⟩

private def s10070 : PLift (exactAt 10070 = (1236,5806685)) :=
  ⟨wheelJump (n:=9932) 138 96629086307959577301863728761398142839255446500299922286703943584972809 101185040033770024044216804130265624396000813 8070633108788284533439018898426672840662769 s9932.down (by decide) (by decide +kernel) (by decide)⟩

private def s10142 : PLift (exactAt 10142 = (1245,5897674)) :=
  ⟨wheelJump (n:=10070) 72 483432666140869824872280229888 1103338337083089903792689166332537753 767646441709959667652674166468411026 s10070.down (by decide) (by decide +kernel) (by decide)⟩

private def s10260 : PLift (exactAt 10260 = (1258,6030303)) :=
  ⟨wheelJump (n:=10142) 118 441358736265232679551995882740227210766382750432797982756 12971754785306621559340652090734250977104552535842793 7585710171396947685899416273436333802983726741786161 s10142.down (by decide) (by decide +kernel) (by decide)⟩

private def s10314 : PLift (exactAt 10314 = (1265,6102320)) :=
  ⟨wheelJump (n:=10260) 54 1862954689467305424779739151 12199860123205266534313157431 8228028586968324609084430306 s10260.down (by decide) (by decide +kernel) (by decide)⟩

private def s10338 : PLift (exactAt 10338 = (1269,6143642)) :=
  ⟨wheelJump (n:=10314) 24 720904 11388986686213471 4137855983972959 s10314.down (by decide) (by decide +kernel) (by decide)⟩

private def s10502 : PLift (exactAt 10502 = (1285,6310586)) :=
  ⟨wheelJump (n:=10338) 164 60708992245820211536099469903838777038892348472487053792635337144868354273516529408 19730532192993418436152517851965611466023970542161487590978516633 5979147292850556931261996238299196121358784302096270683103661420 s10338.down (by decide) (by decide +kernel) (by decide)⟩

private def s10568 : PLift (exactAt 10568 = (1290,6363285)) :=
  ⟨wheelJump (n:=10502) 66 588199194517356349183046208323595 130064237778500013211 108414941604990756947 s10502.down (by decide) (by decide +kernel) (by decide)⟩

private def s10614 : PLift (exactAt 10614 = (1295,6416292)) :=
  ⟨wheelJump (n:=10568) 46 240841483259886476406789 133910752408308126403 49799375821747975731 s10568.down (by decide) (by decide +kernel) (by decide)⟩

private def s10668 : PLift (exactAt 10668 = (1302,6490827)) :=
  ⟨wheelJump (n:=10614) 54 3111617990492166 15517889763226816471177375621 5222344868243240236208349154 s10614.down (by decide) (by decide +kernel) (by decide)⟩

private def s10696 : PLift (exactAt 10696 = (1304,6512205)) :=
  ⟨wheelJump (n:=10668) 28 2251799899473431 114254717 8201528 s10668.down (by decide) (by decide +kernel) (by decide)⟩

private def s10772 : PLift (exactAt 10772 = (1312,6598073)) :=
  ⟨wheelJump (n:=10696) 76 1732061963437553103126799320766174201353 176167232803802012075301694858373 148718672735770950747955710470122 s10696.down (by decide) (by decide +kernel) (by decide)⟩

private def s10800 : PLift (exactAt 10800 = (1315,6630442)) :=
  ⟨wheelJump (n:=10772) 28 90195623942 1256098740991 650786115339 s10772.down (by decide) (by decide +kernel) (by decide)⟩

private def s11058 : PLift (exactAt 11058 = (1339,6892720)) :=
  ⟨wheelJump (n:=10800) 258 15263946150570559088583004926667570067777248730825398051720444470100151844725763143596799112411057342665724795890683062705785337291278642 8414287460068989380466738112146069137874648254484502812206348890191498050142222535335611306568943 4838468632969947740982110826940227670022678419226710376718893540088697072420105546766703652914738 s10800.down (by decide) (by decide +kernel) (by decide)⟩

private def s11070 : PLift (exactAt 11070 = (1341,6914848)) :=
  ⟨wheelJump (n:=11058) 12 1536 122412071 15942333 s11058.down (by decide) (by decide +kernel) (by decide)⟩

private def s11078 : PLift (exactAt 11078 = (1342,6925919)) :=
  ⟨wheelJump (n:=11070) 8 1280 11071 8107 s11070.down (by decide) (by decide +kernel) (by decide)⟩

private def s11252 : PLift (exactAt 11252 = (1360,7126795)) :=
  ⟨wheelJump (n:=11078) 174 4023306731027564697215124462618310818087506733397277448906441792180909214923250926485504 7206346434458201374708025896768472370739196387989530583897661428252410139 506123958014035628745537632270045681545572742176439796089396484601580098 s11078.down (by decide) (by decide +kernel) (by decide)⟩

private def s11384 : PLift (exactAt 11384 = (1374,7285185)) :=
  ⟨wheelJump (n:=11252) 132 62524434133228912979599764523945528738202752723567405636631897722912768 562808582093205840962353948579177390780074795714349283341 390780687527141288682413605268112704743432143192598202533 s11252.down (by decide) (by decide +kernel) (by decide)⟩

private def s11412 : PLift (exactAt 11412 = (1377,7319388)) :=
  ⟨wheelJump (n:=11384) 28 21575499805 1481932956677 1394848153353 s11384.down (by decide) (by decide +kernel) (by decide)⟩

private def s11460 : PLift (exactAt 11460 = (1381,7365138)) :=
  ⟨wheelJump (n:=11412) 48 29311876341920654428466 17112910486329871 5857945935420483 s11412.down (by decide) (by decide +kernel) (by decide)⟩

private def s11550 : PLift (exactAt 11550 = (1391,7480134)) :=
  ⟨wheelJump (n:=11460) 90 29460070459630387586681896729106813071065612324 40440602300822564026590430353019673067023 909274634852859232696908103536269048832 s11460.down (by decide) (by decide +kernel) (by decide)⟩

private def s11780 : PLift (exactAt 11780 = (1411,7713482)) :=
  ⟨wheelJump (n:=11550) 230 77861241369135454142230781108846475982757835574412147444693614779835970911474500540682706575994951482087520008356641047808 2184458068432660204015382079530984713623466136588095976209635195228000563755638569 182292728300050755528143295076417496452948947825194859094337706808748377689824114 s11550.down (by decide) (by decide +kernel) (by decide)⟩

private def s11842 : PLift (exactAt 11842 = (1421,7831626)) :=
  ⟨wheelJump (n:=11780) 62 479615351414392750080 52979953956505601386074203639009476241383 1843347443210187819724980241481415499551 s11780.down (by decide) (by decide +kernel) (by decide)⟩

private def s11904 : PLift (exactAt 11904 = (1426,7891043)) :=
  ⟨wheelJump (n:=11842) 62 2852219896139820677779461179398 236974508210877052757 69491405383627118340 s11842.down (by decide) (by decide +kernel) (by decide)⟩

private def s11924 : PLift (exactAt 11924 = (1428,7914875)) :=
  ⟨wheelJump (n:=11904) 20 529664 141991007 85753446 s11904.down (by decide) (by decide +kernel) (by decide)⟩

private def s11940 : PLift (exactAt 11940 = (1431,7950674)) :=
  ⟨wheelJump (n:=11924) 16 9984 1699216873649 673965808106 s11924.down (by decide) (by decide +kernel) (by decide)⟩

private def s12044 : PLift (exactAt 12044 = (1443,8094574)) :=
  ⟨wheelJump (n:=11940) 104 9743860631803585575501283189518927363204286540940800 8841654411448103057686102328330513065416725815277 8276411847679700665145257732717703458424489884930 s11940.down (by decide) (by decide +kernel) (by decide)⟩

private def s12224 : PLift (exactAt 12224 = (1460,8300797)) :=
  ⟨wheelJump (n:=12044) 180 17129908124305766357803334199936773097069496511897973771568292441663196727315975678651222597765120 2667138240179897469059941218157814828394387941570555167936136407610323 1313888441557135316570884293534112853268843416863016658723922205700946 s12044.down (by decide) (by decide +kernel) (by decide)⟩

private def s12302 : PLift (exactAt 12302 = (1471,8435688)) :=
  ⟨wheelJump (n:=12224) 78 11963156147097949114170544694354773504 942943265131144780511255537660451774835457449 174683985366781464171000965765356854132771430 s12224.down (by decide) (by decide +kernel) (by decide)⟩

private def s12348 : PLift (exactAt 12348 = (1475,8485030)) :=
  ⟨wheelJump (n:=12302) 46 433752939919967759 23154023951068607 15979223721258759 s12302.down (by decide) (by decide +kernel) (by decide)⟩

private def s12410 : PLift (exactAt 12410 = (1481,8559360)) :=
  ⟨wheelJump (n:=12348) 62 185631584799255541927446338602266 3614729603456536540924321 2190840232776842757664795 s12348.down (by decide) (by decide +kernel) (by decide)⟩

private def s12422 : PLift (exactAt 12422 = (1483,8584194)) :=
  ⟨wheelJump (n:=12410) 12 1280 154181873 98356292 s12410.down (by decide) (by decide +kernel) (by decide)⟩

private def s12434 : PLift (exactAt 12434 = (1484,8596627)) :=
  ⟨wheelJump (n:=12422) 12 3848 12433 7347 s12422.down (by decide) (by decide +kernel) (by decide)⟩

private def s12504 : PLift (exactAt 12504 = (1493,8708902)) :=
  ⟨wheelJump (n:=12434) 70 72692631388462673683905373533965056 7317443200454383224293733327924859291 6378994336884510183669323780917592868 s12434.down (by decide) (by decide +kernel) (by decide)⟩

private def s12548 : PLift (exactAt 12548 = (1499,8784084)) :=
  ⟨wheelJump (n:=12504) 44 45101452165120 3870564615224376809072497 3056135602030280492304091 s12504.down (by decide) (by decide +kernel) (by decide)⟩

private def s12606 : PLift (exactAt 12606 = (1505,8859556)) :=
  ⟨wheelJump (n:=12548) 58 6499279654370543967746461184 3961008347900451102242243 2911630549535786578951257 s12548.down (by decide) (by decide +kernel) (by decide)⟩

private def s12672 : PLift (exactAt 12672 = (1514,8973307)) :=
  ⟨wheelJump (n:=12606) 66 135101130370032391125310050658484224 8230184971168696201419251393044324111 4917518443007355948755597954680825334 s12606.down (by decide) (by decide +kernel) (by decide)⟩

private def s12698 : PLift (exactAt 12698 = (1516,8998693)) :=
  ⟨wheelJump (n:=12672) 26 331529 161112233 107734010 s12672.down (by decide) (by decide +kernel) (by decide)⟩

private def s12714 : PLift (exactAt 12714 = (1518,9024109)) :=
  ⟨wheelJump (n:=12698) 16 590348294 161493239 151382081 s12698.down (by decide) (by decide +kernel) (by decide)⟩

private def s12810 : PLift (exactAt 12810 = (1527,9139012)) :=
  ⟨wheelJump (n:=12714) 96 736360164944345098698833917519293389195838720 9011357026305612194880480026601396167 7975251414887117072431180378089957331 s12714.down (by decide) (by decide +kernel) (by decide)⟩

private def s12968 : PLift (exactAt 12968 = (1544,9358257)) :=
  ⟨wheelJump (n:=12810) 158 45531307145816313994376044904522708106996668792113441437170336013335399379045974027 7553100214824223419364041436929011233057282961367849875240698213214981 5548230211882057649946487581394629753320924394210533195523014814599966 s12810.down (by decide) (by decide +kernel) (by decide)⟩

private def s12988 : PLift (exactAt 12988 = (1547,9397192)) :=
  ⟨wheelJump (n:=12968) 20 2304 2186032969361 1136345688473 s12968.down (by decide) (by decide +kernel) (by decide)⟩

private def s13034 : PLift (exactAt 13034 = (1552,9462245)) :=
  ⟨wheelJump (n:=12988) 46 193876937539350261138703 372808469405841163237 273368032701469285805 s12988.down (by decide) (by decide +kernel) (by decide)⟩

private def s13050 : PLift (exactAt 13050 = (1555,9501374)) :=
  ⟨wheelJump (n:=13034) 16 1536 2218872720959 2047174268350 s13034.down (by decide) (by decide +kernel) (by decide)⟩

private def s13164 : PLift (exactAt 13164 = (1566,9645709)) :=
  ⟨wheelJump (n:=13050) 114 711077942716785135812788364987904081873024386982070060303 1984980163133405625108734165291169019750977181 1566973265986579535182915444024831463778914775 s13050.down (by decide) (by decide +kernel) (by decide)⟩

private def s13314 : PLift (exactAt 13314 = (1581,9844318)) :=
  ⟨wheelJump (n:=13164) 150 3020997516983611335810074055948785531065333667344969994383866281357201800953862 67386691188073424763071907547493766087785455224598513568331967 63846595009551328274760840302994946193376832099252706353628277 s13164.down (by decide) (by decide +kernel) (by decide)⟩

private def s13370 : PLift (exactAt 13370 = (1586,9911019)) :=
  ⟨wheelJump (n:=13314) 56 4332861139450523609875873801 422484225301410698897 207755117157544057427 s13314.down (by decide) (by decide +kernel) (by decide)⟩

private def s13670 : PLift (exactAt 13670 = (1614,10289457)) :=
  ⟨wheelJump (n:=13370) 300 8778185022592978743503146762731605693298757214945009260416825544437241773462167574911602557656207363436823521669441682428663685404336016168470218085814192155133973 46045261030099398231136995960234755642788792633708502566093353693963606033281999653869180261276730453602232403886271 22436157582454307204248118780795655015748777817985643192476172849984158308441288340854517681590506794507566126106142 s13370.down (by decide) (by decide +kernel) (by decide)⟩

private def s13752 : PLift (exactAt 13752 = (1626,10453929)) :=
  ⟨wheelJump (n:=13670) 82 9874912665139024086848430697204819165189 43946330358101907584528364671679057763963373842249 5600361388270458068300328163350869379742057886382 s13670.down (by decide) (by decide +kernel) (by decide)⟩

private def s14010 : PLift (exactAt 14010 = (1653,10828600)) :=
  ⟨wheelJump (n:=13752) 258 930353657340986086311706936569306390927265544246077013941319898662555406217636429051173906698638675744629861510550537051445771646279876616 6943245290490479526497774174728615389199030505540467742211198325838183964815858530350563948413665184411620418513 81183405199089374205096545648423744589349451056206515770802883112556556436390640594049569495828892332464687097 s13752.down (by decide) (by decide +kernel) (by decide)⟩

private def s14134 : PLift (exactAt 14134 = (1663,10969210)) :=
  ⟨wheelJump (n:=14010) 124 165451383972332398759080361196700324025477613778428714849162178475264 302101633718097040214388909239335995664133 208734261215664762900278341918068339965968 s14010.down (by decide) (by decide +kernel) (by decide)⟩

private def s14244 : PLift (exactAt 14244 = (1673,11111032)) :=
  ⟨wheelJump (n:=14134) 110 344340478101788777435593229507992563569026801367961839393 329173660047350679017556621537672528482453 327563368083813769941771780654762265291906 s14134.down (by decide) (by decide +kernel) (by decide)⟩

private def s14304 : PLift (exactAt 14304 = (1678,11182409)) :=
  ⟨wheelJump (n:=14244) 60 3092374288974270818627549265920 592841883043298670601 373352003851915148626 s14244.down (by decide) (by decide +kernel) (by decide)⟩

private def s14516 : PLift (exactAt 14516 = (1699,11484970)) :=
  ⟨wheelJump (n:=14304) 212 1696164424420544825945017111874457007265273922203175550830984525586805021826490856545665702241324976384747301438740 2139949887665136820688507718199939485475256706694553930354262669295212714119995290034333 650325325680549935346565177158916313228864625997294247154733669973468568123068474783673 s14304.down (by decide) (by decide +kernel) (by decide)⟩

private def s14732 : PLift (exactAt 14732 = (1724,11850461)) :=
  ⟨wheelJump (n:=14516) 216 197022055520824623712557873227744482840185975023742354673424802200263817814860593265625106227790192742865684180239872 132832973404838649285662388976307329497804908943914962430370352077546851519134797700854647012394045310271 103720438223779853867900655926927250571103433494512808013126712970325833842742264927685100875603694754784 s14516.down (by decide) (by decide +kernel) (by decide)⟩

private def s14898 : PLift (exactAt 14898 = (1746,12176371)) :=
  ⟨wheelJump (n:=14732) 166 12930404472748948570487813364594255790772658537817397186515705767973744468487951727919104 56857899630179288301067777007760940728381199772666246968777757302683013466724845442272407661 19076074505702730406614056848346710343276417684982379007372832262501232725067481011638225126 s14732.down (by decide) (by decide +kernel) (by decide)⟩

private def s15078 : PLift (exactAt 15078 = (1761,12401294)) :=
  ⟨wheelJump (n:=14898) 180 763898205954350717730848695532095108246866078070816485868856307125383905651879885947668503 435610927960609024457187064975313608677136463651211776556914897 307280487071541109018820971987375200063405749111989852404352015 s14898.down (by decide) (by decide +kernel) (by decide)⟩

private def s15280 : PLift (exactAt 15280 = (1784,12750523)) :=
  ⟨wheelJump (n:=15078) 202 11098391258100334168181141502297471504165992410850097492307835499488794874437411002624487035699208 1484954237742674117525084304956569930813705623200063971422271711241629321338997400715815920576483 791755887856408662994487504343349438958496087122715386069462449417847517594050439650526866637602 s15078.down (by decide) (by decide +kernel) (by decide)⟩

private def s15332 : PLift (exactAt 15332 = (1792,12872997)) :=
  ⟨wheelJump (n:=15280) 52 37781093596276193230856 3017376333109442756964915093831947 604115847882719512578663590569891 s15280.down (by decide) (by decide +kernel) (by decide)⟩

private def s15512 : PLift (exactAt 15512 = (1811,13166066)) :=
  ⟨wheelJump (n:=15332) 180 50649499089385636247893437001413931200039685569427704472296213802291835384007819596102712369419 37676173517869378545161332344586813381405608027064424207546993647703258337782131 6146452245210584582126907515419173449274815385980294054591465553059093147255113 s15332.down (by decide) (by decide +kernel) (by decide)⟩

private def s15602 : PLift (exactAt 15602 = (1819,13290578)) :=
  ⟨wheelJump (n:=15512) 90 51715863676915858328483855797702808892565161245 3443230283711391821973736239167281 2780918523568255095035572651776573 s15512.down (by decide) (by decide +kernel) (by decide)⟩

private def s15648 : PLift (exactAt 15648 = (1825,13384364)) :=
  ⟨wheelJump (n:=15602) 46 2533309150535936 14585438498837417607565277 6487006455651055863008462 s15602.down (by decide) (by decide +kernel) (by decide)⟩

private def s15650 : PLift (exactAt 15650 = (1826,13400013)) :=
  ⟨wheelJump (n:=15648) 2 0 15649 2156 s15648.down (by decide) (by decide +kernel) (by decide)⟩

private def s15662 : PLift (exactAt 15662 = (1827,13415674)) :=
  ⟨wheelJump (n:=15650) 12 5 15661 13179 s15650.down (by decide) (by decide +kernel) (by decide)⟩

private def s16044 : PLift (exactAt 16044 = (1865,14017546)) :=
  ⟨wheelJump (n:=15662) 382 9889723442753989763535912737677512400705712353886917661824931480583234866514234353768136534009071124854818457487870159777115686011667097468067374786327885025033742547833814284638767974102200072844814124649938944 3881754877857432858988594334522022628352510750577783620143557111259819393950017077957326228974913884148767300699795803843618483047999974725071453800236826393723 1962334504061708267445210605469102056314782217933183711147484063189470773301822955365506421661617306461301646417681801424170582028174885175942529661494906400354 s15662.down (by decide) (by decide +kernel) (by decide)⟩

private def s16140 : PLift (exactAt 16140 = (1878,14226691)) :=
  ⟨wheelJump (n:=16044) 96 35658895362080374814609207919220418700407472133 4836673561335715504634404468237360521513698962062326629 4646826744172808310618754695164042918287756653164890710 s16044.down (by decide) (by decide +kernel) (by decide)⟩

private def s16362 : PLift (exactAt 16362 = (1897,14535528)) :=
  ⟨wheelJump (n:=16140) 222 52050067621090635472768184118032209426154555889572248900023175703864735465441223629800506124078674277277802482776350976 101971176138024404129855090584791776720386748332978651542621480188164904194024807 68952845666742919285964754669220303884789433554342419129604676564759437250187318 s16140.down (by decide) (by decide +kernel) (by decide)⟩

private def s16426 : PLift (exactAt 16426 = (1903,14633890)) :=
  ⟨wheelJump (n:=16362) 64 25961484329050730724609157027071488 19411269273158359466058089 4684334304882198282558783 s16362.down (by decide) (by decide +kernel) (by decide)⟩

private def s16448 : PLift (exactAt 16448 = (1906,14683197)) :=
  ⟨wheelJump (n:=16426) 22 336068608 4439783622277 1265440696654 s16426.down (by decide) (by decide +kernel) (by decide)⟩

private def s16452 : PLift (exactAt 16452 = (1907,14699648)) :=
  ⟨wheelJump (n:=16448) 4 0 16451 12635 s16448.down (by decide) (by decide +kernel) (by decide)⟩

private def s16562 : PLift (exactAt 16562 = (1917,14864748)) :=
  ⟨wheelJump (n:=16452) 110 343281246220536643091724467903825499341747598174773720576 1504738273989279550999841478783704418685951 580641049983070883543390029344005551748067 s16452.down (by decide) (by decide +kernel) (by decide)⟩

private def s16650 : PLift (exactAt 16650 = (1925,14997630)) :=
  ⟨wheelJump (n:=16562) 88 116991800037609210026044704935180550551905280 5794350316751270867116634298374443 4532714120854473806672175885725070 s16562.down (by decide) (by decide +kernel) (by decide)⟩

private def s16662 : PLift (exactAt 16662 = (1928,15047599)) :=
  ⟨wheelJump (n:=16650) 12 0 4621023434327 4227967579612 s16650.down (by decide) (by decide +kernel) (by decide)⟩

private def s16808 : PLift (exactAt 16808 = (1939,15231584)) :=
  ⟨wheelJump (n:=16662) 146 11854128947313501147716022641313914798068406365821761867845253562858951681801 28660039248311168234582302373400426082065152771 24261140470919822655351649292943281220119410724 s16662.down (by decide) (by decide +kernel) (by decide)⟩

private def s16832 : PLift (exactAt 16832 = (1943,15298878)) :=
  ⟨wheelJump (n:=16808) 24 86050816 80106032686840247 42234914798044864 s16808.down (by decide) (by decide +kernel) (by decide)⟩

private def s16938 : PLift (exactAt 16938 = (1954,15484763)) :=
  ⟨wheelJump (n:=16832) 106 135374193750398500269389024846378020347315512 32089418968319119723946370374846438396575148743 25636859962733968990916110129116328505407079037 s16832.down (by decide) (by decide +kernel) (by decide)⟩

private def s17108 : PLift (exactAt 17108 = (1972,15791247)) :=
  ⟨wheelJump (n:=16938) 170 21407567360767464213259748374313976698417982134289673763439943320600542205861664653318 14467940034131369211561533882622651484525295108486228509343244415908025772627 6161564775847249636358900152740508265957072853869991975027243968370839403814 s16938.down (by decide) (by decide +kernel) (by decide)⟩

private def s17190 : PLift (exactAt 17190 = (1979,15911322)) :=
  ⟨wheelJump (n:=17108) 82 6864164529164297035199444329282393880099 436996830556297140744984342437 28062667097504335590584136521 s17108.down (by decide) (by decide +kernel) (by decide)⟩

private def s17240 : PLift (exactAt 17240 = (1985,16014602)) :=
  ⟨wheelJump (n:=17190) 50 6087130982168399218675200 26012894228091109760711491 18810928761426961970992295 s17190.down (by decide) (by decide +kernel) (by decide)⟩

private def s17468 : PLift (exactAt 17468 = (2008,16414047)) :=
  ⟨wheelJump (n:=17240) 228 23301361436037439810671530954095702110301537133759024548278101626787896322192152887888356975047533733273476524970097383189 32637677498261636953144082613686127250749738733207675287467269623849055980202575831897663385104571 28575700181158093202134525463993013903826347798702323936287867594662525092029052324894032651091633 s17240.down (by decide) (by decide +kernel) (by decide)⟩

private def s17490 : PLift (exactAt 17490 = (2012,16483967)) :=
  ⟨wheelJump (n:=17468) 22 12800 93361019440624729 78097126035378448 s17468.down (by decide) (by decide +kernel) (by decide)⟩

private def s17572 : PLift (exactAt 17572 = (2019,16606642)) :=
  ⟨wheelJump (n:=17490) 82 1712294890880121003161040288464251453440 507694693482408485554272714197 369416535326811611625427235039 s17490.down (by decide) (by decide +kernel) (by decide)⟩

private def s17714 : PLift (exactAt 17714 = (2034,16871199)) :=
  ⟨wheelJump (n:=17572) 142 5094878463819534123598019905083404836773944708220334163423710185303665811652608 4970477233641723101445535935376233790386493774464934917039847339 529735416933905295216740579113413469373706769111753524298186110 s17572.down (by decide) (by decide +kernel) (by decide)⟩

private def s17808 : PLift (exactAt 17808 = (2043,17031092)) :=
  ⟨wheelJump (n:=17714) 94 201229380502590387375808998048387778956235270 176310566559151284603391686334057734221 152783829028601277420970271515803138422 s17714.down (by decide) (by decide +kernel) (by decide)⟩

private def s17940 : PLift (exactAt 17940 = (2057,17281516)) :=
  ⟨wheelJump (n:=17808) 132 269168107539294430110177574561902120524274791453376571629856660007360261 343287644824923512771633858048723532115843751588702097710443 94414937984913906396021520889094664944696007380681649674587 s17808.down (by decide) (by decide +kernel) (by decide)⟩

private def s17954 : PLift (exactAt 17954 = (2057,17281516)) :=
  ⟨wheelJump (n:=17940) 14 396865 1 0 s17940.down (by decide) (by decide +kernel) (by decide)⟩

private def s18044 : PLift (exactAt 18044 = (2067,17461434)) :=
  ⟨wheelJump (n:=17954) 90 178930380674081287837335150977539933248749568 3554188013220756355924096846833018843998917 838872450461885273000375565479843778544982 s17954.down (by decide) (by decide +kernel) (by decide)⟩

private def s18128 : PLift (exactAt 18128 = (2077,17642280)) :=
  ⟨wheelJump (n:=18044) 84 38594769351647986326102115850238558208 3741825042193779340620787157204368187794421 1936122123707756061502074880865176487848877 s18044.down (by decide) (by decide +kernel) (by decide)⟩

private def s18336 : PLift (exactAt 18336 = (2101,18079856)) :=
  ⟨wheelJump (n:=18128) 208 6613826391907312189560586164899704290410628989938801110834750803849363840892413198311236436884748077496682217472 1820360834142979479371010541504389101360510167680062659957882259276330169861644168408088615366328193381 604907553726402943943695789094437689523032588039272660250946825886109402815176921214438537894353333641 s18128.down (by decide) (by decide +kernel) (by decide)⟩

private def s18458 : PLift (exactAt 18458 = (2115,18337528)) :=
  ⟨wheelJump (n:=18336) 122 14462447283160484492691608396285972744700613671110172903604229 511842770883126896249427405174162168875073238699346242877791 178260978184837893449324592505710320171584837933272703222126 s18336.down (by decide) (by decide +kernel) (by decide)⟩

private def s18618 : PLift (exactAt 18618 = (2129,18597040)) :=
  ⟨wheelJump (n:=18458) 160 136920555993095904038202691244583054838305045734740637498854795994952525211414368768 565450366196624726899612058815006733480154335189021439620963 422087403043997816733425067941549272602674807172874430656932 s18458.down (by decide) (by decide +kernel) (by decide)⟩

private def s18718 : PLift (exactAt 18718 = (2136,18727793)) :=
  ⟨wheelJump (n:=18618) 100 9736689468632530591694313419520774643507056190293269 793364757329559096852971048279 769768210466426184602548393083 s18618.down (by decide) (by decide +kernel) (by decide)⟩

private def s18900 : PLift (exactAt 18900 = (2150,18990911)) :=
  ⟨wheelJump (n:=18718) 182 12858004206480395554729175100691201370263719755699475207021453576920813969826461822413837185200128 685948220378802943844300210755968196327790817583409888663833 431693262831943960057682707751371405121905259522842781723674 s18718.down (by decide) (by decide +kernel) (by decide)⟩

private def s18914 : PLift (exactAt 18914 = (2152,19028735)) :=
  ⟨wheelJump (n:=18900) 14 20 357663743 314979648 s18900.down (by decide) (by decide +kernel) (by decide)⟩

private def s19088 : PLift (exactAt 19088 = (2169,19351960)) :=
  ⟨wheelJump (n:=18914) 174 83623194211336117825665885808546255817405136693096893210992769014707304666272563200 5545251766509573930887967043883426228241411972654506270279518157471026817 1919633573437175999683487924606653538930050509711321327014743302230114639 s18914.down (by decide) (by decide +kernel) (by decide)⟩

private def s19100 : PLift (exactAt 19100 = (2169,19351960)) :=
  ⟨wheelJump (n:=19088) 12 587603464 1 0 s19088.down (by decide) (by decide +kernel) (by decide)⟩

private def s19214 : PLift (exactAt 19214 = (2179,19543676)) :=
  ⟨wheelJump (n:=19100) 114 13480976737623260699963806009906394038531215335624240 6707766392754874705698362676005509136015347 101681335591074926580383013366988918186895 s19100.down (by decide) (by decide +kernel) (by decide)⟩

private def s19302 : PLift (exactAt 19302 = (2188,19717001)) :=
  ⟨wheelJump (n:=19214) 88 249663818158083710343922896113217285402329093 364388655728656920488346283290348018437 192187078097788034454191195812561598493 s19214.down (by decide) (by decide +kernel) (by decide)⟩

private def s19404 : PLift (exactAt 19404 = (2197,19891276)) :=
  ⟨wheelJump (n:=19302) 102 863899463832846109052676093458981103992397287569495344 382761104447125501297470815214383409011 65541644499094877925819469598351865935 s19302.down (by decide) (by decide +kernel) (by decide)⟩

private def s19482 : PLift (exactAt 19482 = (2210,20144051)) :=
  ⟨wheelJump (n:=19404) 78 1547547830635279954399461382 56790659267279427395809474629069044090913624858052328419 4895019956505333764629798266911689652716747027020671297 s19404.down (by decide) (by decide +kernel) (by decide)⟩

private def s19610 : PLift (exactAt 19610 = (2225,20437298)) :=
  ⟨wheelJump (n:=19482) 128 215681644680345221798263287563156234137326480402448830961470844962304 23287413615098572579873521898709986829089992749182401754296755161 10378571166653186623056624173262681220160774574615943391213124628 s19482.down (by decide) (by decide +kernel) (by decide)⟩

private def s19854 : PLift (exactAt 19854 = (2246,20852181)) :=
  ⟨wheelJump (n:=19610) 244 123903677062290376110980433943981909164295504249200712659442196367949090685291357878920842988750364826668912456338519283953501276933 1621049753011163744784994646105562796211829426760551634682923681887615853222261167935658967 989837030905126212952020919805879994460237048666650339898754184945401214434529787674763519 s19610.down (by decide) (by decide +kernel) (by decide)⟩

private def s19864 : PLift (exactAt 19864 = (2247,20872042)) :=
  ⟨wheelJump (n:=19854) 10 0 19861 1690 s19854.down (by decide) (by decide +kernel) (by decide)⟩

private def s20246 : PLift (exactAt 20246 = (2288,21694303)) :=
  ⟨wheelJump (n:=19864) 382 4954493243597488495118937134552618464795802511290863888398353036522947477306360924020581491707847634125531225111473961933279673212423876492532438486226723595907175509300781103349923443417335638164788017719742208 246051515915564098017277241287151879978912362704147202907812803830025765297705894685205330160635214514080383018351682558751421629872825089055568805281698922196475693492469655173 33422885640538643792419020032778715204958459094400460923778561913411334285913352231263008279626792815337623439590725669121233214496816408060758885763683050582251961267469879189 s19864.down (by decide) (by decide +kernel) (by decide)⟩

private def s20270 : PLift (exactAt 20270 = (2291,21755082)) :=
  ⟨wheelJump (n:=20246) 24 25954359040 8315661062041 7853869705022 s20246.down (by decide) (by decide +kernel) (by decide)⟩

private def s20354 : PLift (exactAt 20354 = (2299,21917690)) :=
  ⟨wheelJump (n:=20270) 84 2003582602393079159845466188687700769376261 29134888702510735264754218538403137 23614384626920477117834663683190856 s20270.down (by decide) (by decide +kernel) (by decide)⟩

private def s20358 : PLift (exactAt 20358 = (2300,21938047)) :=
  ⟨wheelJump (n:=20354) 4 0 20357 3433 s20354.down (by decide) (by decide +kernel) (by decide)⟩

private def s20394 : PLift (exactAt 20394 = (2304,22019557)) :=
  ⟨wheelJump (n:=20358) 36 9917818077184 172426175587329067 141579849623034279 s20358.down (by decide) (by decide +kernel) (by decide)⟩

private def s20550 : PLift (exactAt 20550 = (2319,22326690)) :=
  ⟨wheelJump (n:=20394) 156 1044390408790097479371904568849265944215781371928018706547718600800664891165440 46613258078524701246693280978072964481452349312904066700923501183 45074265106014769100631944393220408721796192950403601587395886396 s20394.down (by decide) (by decide +kernel) (by decide)⟩

private def s20628 : PLift (exactAt 20628 = (2325,22450234)) :=
  ⟨wheelJump (n:=20550) 78 1745002537863942387519159404711426273451520 76211467398400221406794827 46155257250366722417172821 s20550.down (by decide) (by decide +kernel) (by decide)⟩

private def s20682 : PLift (exactAt 20682 = (2329,22532858)) :=
  ⟨wheelJump (n:=20628) 54 52038275175157128495127 182047322233097297 15736146489391928 s20628.down (by decide) (by decide +kernel) (by decide)⟩

private def s20720 : PLift (exactAt 20720 = (2333,22615694)) :=
  ⟨wheelJump (n:=20682) 38 19422043976516614 183923108217729373 131814188192184573 s20682.down (by decide) (by decide +kernel) (by decide)⟩

private def s20750 : PLift (exactAt 20750 = (2337,22698664)) :=
  ⟨wheelJump (n:=20720) 30 738199816 185116144572342899 83814379751688210 s20720.down (by decide) (by decide +kernel) (by decide)⟩

private def s21010 : PLift (exactAt 21010 = (2361,23199792)) :=
  ⟨wheelJump (n:=20750) 260 3830265731570872550967981242402854949265287898772793663781273186293543025506225275481507521507378221958949229700361522882000511362793472 47166148138751995062504946452184181804666274006750903048483182102955737524633005160419273497311293146977 29565719356300448636852540696174176092493472166306826448636372460550680422462916895334414559500007699976 s20750.down (by decide) (by decide +kernel) (by decide)⟩

private def s21012 : PLift (exactAt 21012 = (2362,23220803)) :=
  ⟨wheelJump (n:=21010) 2 0 21011 5356 s21010.down (by decide) (by decide +kernel) (by decide)⟩

private def s21024 : PLift (exactAt 21024 = (2366,23304875)) :=
  ⟨wheelJump (n:=21012) 12 0 195148638308328577 10309290229709660 s21012.down (by decide) (by decide +kernel) (by decide)⟩

private def s21032 : PLift (exactAt 21032 = (2367,23325906)) :=
  ⟨wheelJump (n:=21024) 8 8 21031 2138 s21024.down (by decide) (by decide +kernel) (by decide)⟩

private def s21180 : PLift (exactAt 21180 = (2381,23621610)) :=
  ⟨wheelJump (n:=21032) 148 6784899781141867799350522742305847170658228123047026987080702537518807325238 3517203008779894582958476882502345962893511023654876863986727 710388478628232161045549016913296023482334876290638381882085 s21032.down (by decide) (by decide +kernel) (by decide)⟩

private def s21284 : PLift (exactAt 21284 = (2391,23833916)) :=
  ⟨wheelJump (n:=21180) 104 147136034306427668170243754380037351894761597100250628125 18604452468383105520063772360211191420510261 6003571131152589814704158882379916041050690 s21180.down (by decide) (by decide +kernel) (by decide)⟩

private def s21392 : PLift (exactAt 21392 = (2401,24047406)) :=
  ⟨wheelJump (n:=21284) 108 3448114967060718706404754062176455097639366533554189598 19668502292356781974705291834490515059962221 5804733109666766356749783777226015687487974 s21284.down (by decide) (by decide +kernel) (by decide)⟩

private def s21564 : PLift (exactAt 21564 = (2420,24455653)) :=
  ⟨wheelJump (n:=21392) 172 21475778849947194211193887859373019758890040173080915913510276579522922700370440880128 20473612451440145565895224603833634796554431715934673666805547963625723114649650057 16577453675481021646614581014646277662827429186073927216232509408583300421288994747 s21392.down (by decide) (by decide +kernel) (by decide)⟩

private def s21768 : PLift (exactAt 21768 = (2442,24932221)) :=
  ⟨wheelJump (n:=21564) 204 211001877045589692765332256144804787018436245671259152934926631256437524313891429651769383343866450894914816 242888258120188585962498489734487297785941377995959651712123047102868426303510600672382600876779 224335386312226366176845834177535528889437059573994995284735111604909223064385527027943364936048 s21564.down (by decide) (by decide +kernel) (by decide)⟩

private def s21774 : PLift (exactAt 21774 = (2443,24953994)) :=
  ⟨wheelJump (n:=21768) 6 5 21773 17500 s21768.down (by decide) (by decide +kernel) (by decide)⟩

private def s21800 : PLift (exactAt 21800 = (2445,24997580)) :=
  ⟨wheelJump (n:=21774) 26 150474853134 474934813 124845646 s21774.down (by decide) (by decide +kernel) (by decide)⟩

private def s21962 : PLift (exactAt 21962 = (2461,25347600)) :=
  ⟨wheelJump (n:=21800) 162 27372138299786501773116369175158932056920197393143161923234877263177574777907621410816 2751376510645512388871586292887039145130090603242657176202794228766781 1148147326607363593723921259496144047850447463128637141119528085139335 s21800.down (by decide) (by decide +kernel) (by decide)⟩

private def s22112 : PLift (exactAt 22112 = (2479,25744452)) :=
  ⟨wheelJump (n:=21962) 150 1277783797413173157453823519380033609699318540416342261357844477567410836094725 1514943224933996390509263586542255758437085680576959366727091496358267260822239 755229006629721441027533292855076333788199661719219706537266497693882665357136 s21962.down (by decide) (by decide +kernel) (by decide)⟩

private def s22134 : PLift (exactAt 22134 = (2482,25810837)) :=
  ⟨wheelJump (n:=22112) 22 1288 10835428536311 2136386525071 s22112.down (by decide) (by decide +kernel) (by decide)⟩

private def s22156 : PLift (exactAt 22156 = (2484,25855137)) :=
  ⟨wheelJump (n:=22134) 22 524294 490622491 182668392 s22134.down (by decide) (by decide +kernel) (by decide)⟩

private def s22538 : PLift (exactAt 22538 = (2518,26614781)) :=
  ⟨wheelJump (n:=22156) 382 4931408486606925486045816589095479791366671550661381610087335609708307607002342056275973219014307216193368088716793758070229071867684653193861454356915478689940293381156054738353919127204723608426997774025883648 7418016762442966397273340558179641227533395631181982595865967418048404899558538718975344468786943869236858730596640986787147419249715689040750070267 4301114233906139203881183665775028999798615615897554807741673016227970534916199331817513910460587605942602134816791268263604621564268668884595243852 s22156.down (by decide) (by decide +kernel) (by decide)⟩

private def s22640 : PLift (exactAt 22640 = (2529,26863254)) :=
  ⟨wheelJump (n:=22538) 102 8797554777854190344434129253981508770388951171072 781170044898264631359663701500162699128709127687 508110968929610586468693902007316180831121858572 s22538.down (by decide) (by decide +kernel) (by decide)⟩

private def s22752 : PLift (exactAt 22752 = (2543,27181088)) :=
  ⟨wheelJump (n:=22640) 112 69048142660437530138600187161390895328132001372401660069120 9660650724609954978281989324081705899580258530276684235995461 8532211516153933770520104490582567373788691744378688943482151 s22640.down (by decide) (by decide +kernel) (by decide)⟩

private def s22920 : PLift (exactAt 22920 = (2557,27500768)) :=
  ⟨wheelJump (n:=22752) 168 766404247874436851374109656401683195675888616051606655264285073117549504253194395334346014 10476401412065417606084240542653403034224045881806203134694351 1769363096542101508811089070876958136522562720100050832248385 s22752.down (by decide) (by decide +kernel) (by decide)⟩

private def s23030 : PLift (exactAt 23030 = (2570,27799567)) :=
  ⟨wheelJump (n:=22920) 110 1204762969261808168223807313344964643928093184 499641464114451026264129452535079850183124322747807639731 480489652760091171810607623617541246681710216614704563970 s22920.down (by decide) (by decide +kernel) (by decide)⟩

private def s23118 : PLift (exactAt 23118 = (2581,28053334)) :=
  ⟨wheelJump (n:=23030) 88 312648035929252119729243820416727728374415375 985064485677254694856667301868783822245355035353 129137808901815689295844873462771698496424458634 s23030.down (by decide) (by decide +kernel) (by decide)⟩

private def s23132 : PLift (exactAt 23132 = (2582,28076465)) :=
  ⟨wheelJump (n:=23118) 14 3279134 23131 13282 s23118.down (by decide) (by decide +kernel) (by decide)⟩

private def s23168 : PLift (exactAt 23168 = (2585,28145934)) :=
  ⟨wheelJump (n:=23132) 36 2533301214520328 12416787730079 1089558857894 s23132.down (by decide) (by decide +kernel) (by decide)⟩

private def s23228 : PLift (exactAt 23228 = (2592,28308333)) :=
  ⟨wheelJump (n:=23168) 60 1630841133574319568289398792 3617399691941386752302155855261 1804103739313780155257585061993 s23168.down (by decide) (by decide +kernel) (by decide)⟩

private def s23302 : PLift (exactAt 23302 = (2598,28448013)) :=
  ⟨wheelJump (n:=23228) 74 958235145351963193240722898872915020220678 159183202536714412166718911 65255862509406930732969472 s23228.down (by decide) (by decide +kernel) (by decide)⟩

private def s23670 : PLift (exactAt 23670 = (2633,29270606)) :=
  ⟨wheelJump (n:=23302) 368 132669517611910474761542209063514966850193081098876644811972933255843881970116547168550225519433621665238715911287004946184512485520651735088072001559751665211582906032552961573985980073415540741 974826850774017824722312827359937050620614225174378839090583919449490993326843490608575205459346609185687986215528973774633843440340480076600725287889423 939535186368008005765072537075490833899017221789013732121810918695727347786923832411146297615425942747347256230949730825509715176726208612560435644311546 s23302.down (by decide) (by decide +kernel) (by decide)⟩

private def s23684 : PLift (exactAt 23684 = (2635,29317954)) :=
  ⟨wheelJump (n:=23670) 14 327680 560458267 314052413 s23670.down (by decide) (by decide +kernel) (by decide)⟩

private def s23912 : PLift (exactAt 23912 = (2661,29937024)) :=
  ⟨wheelJump (n:=23684) 228 12911682812514446000472568680713130404803877748632984837428120589741478025876314732919748517529306696817208247865005637632 625002549556926986372901140179266454717689635471265495920199502408419824041746841056187064951805242523239893750573 195569717275549533033434261012358704398442073524474257626867617995999344630544334846245823173577264676092376402313 s23684.down (by decide) (by decide +kernel) (by decide)⟩

private def s24066 : PLift (exactAt 24066 = (2676,30296981)) :=
  ⟨wheelJump (n:=23912) 154 3821260857656975284586827227389166194967843250929275421939484125299601403480320 503942477252055128488740502784961579970304023977805166317777995767 385073174617722698325612141405427306507548383504748202614114680239 s23912.down (by decide) (by decide +kernel) (by decide)⟩

private def s24330 : PLift (exactAt 24330 = (2702,30925419)) :=
  ⟨wheelJump (n:=24066) 264 75118994546276043974467114063860573669005726461865647256789172464165596424275909563830078470220185998232698707597020229999291851204280843239444 923556015911870143383641880936855455392303162698456218261334936960345697558517825267718249115576283945508135382597 370888722911567196065771577430085283754718221993424401592754459534396335593996936207423113367840900529252679912092 s24066.down (by decide) (by decide +kernel) (by decide)⟩

private def s24414 : PLift (exactAt 24414 = (2710,31120449)) :=
  ⟨wheelJump (n:=24330) 84 960296778156204969888449796289517598146574 124764169928916941749794820643720311 18417947114020185365085002209236551 s24330.down (by decide) (by decide +kernel) (by decide)⟩

private def s24448 : PLift (exactAt 24448 = (2714,31218171)) :=
  ⟨wheelJump (n:=24414) 34 111753428992 356228988431900323 57758503708019184 s24414.down (by decide) (by decide +kernel) (by decide)⟩

private def s24470 : PLift (exactAt 24470 = (2715,31242640)) :=
  ⟨wheelJump (n:=24448) 22 90330501643 24469 23567 s24448.down (by decide) (by decide +kernel) (by decide)⟩

private def s24684 : PLift (exactAt 24684 = (2733,31684996)) :=
  ⟨wheelJump (n:=24470) 214 1693066696750950701258224407389471615868290268020413822979763675429819256466575356005647616757188482706314062397440 10689551135271143342688847937157041429117921468474498135449370391692243038212487 2335241801941945180521564600915884966900574907280846751389084178041718663304678 s24470.down (by decide) (by decide +kernel) (by decide)⟩

private def s24830 : PLift (exactAt 24830 = (2745,31982108)) :=
  ⟨wheelJump (n:=24684) 146 602028443440967815114398752665086229720540894541999028231116267507520251625472 53071306107484909742740366840357589108968669526467813 24743960945972205614915848993742689317563057246000481 s24684.down (by decide) (by decide +kernel) (by decide)⟩

private def s25118 : PLift (exactAt 25118 = (2772,32656373)) :=
  ⟨wheelJump (n:=24830) 288 1234714120996795684561360649214377081092648325016538060400198025620562435270821933040978603018396965769399547425657661539151242394329955632213879954697 53893814206030784075438228201994288084583138728943618838342617840694937187985375984304046020599504002855224197499549943 7272186913524768214534575594257546404896904325222208865251271835697999203950176281776006363663973907828551435329736748 s24830.down (by decide) (by decide +kernel) (by decide)⟩

private def s25154 : PLift (exactAt 25154 = (2776,32756921)) :=
  ⟨wheelJump (n:=25118) 36 16540254994432 399257916292319197 283806403973792159 s25118.down (by decide) (by decide +kernel) (by decide)⟩

private def s25212 : PLift (exactAt 25212 = (2781,32882796)) :=
  ⟨wheelJump (n:=25154) 58 635440425820778282214932628741 10112237007170698768219 5883213356418527961605 s25154.down (by decide) (by decide +kernel) (by decide)⟩

private def s25448 : PLift (exactAt 25448 = (2805,33490674)) :=
  ⟨wheelJump (n:=25212) 236 259947113724635703141062783262259823872892604599295580175788658254682411952997013878392638096311756730842635264210994907333020425 4858316235517261514705139456915805265125656092738772380041413058813178167757922862417442751678432185435599 72674031874145249309970538254591143763047591184278416445667601948128817698397435208170243226513729728842 s25212.down (by decide) (by decide +kernel) (by decide)⟩

private def s25454 : PLift (exactAt 25454 = (2806,33516127)) :=
  ⟨wheelJump (n:=25448) 6 15 25453 20876 s25448.down (by decide) (by decide +kernel) (by decide)⟩

private def s25594 : PLift (exactAt 25594 = (2818,33822477)) :=
  ⟨wheelJump (n:=25454) 140 137814071052799258414549488990608099122779997607480453528521695893160722432 76635494971574253786121779379398808794163433088245539 69774156598160245403394317647317992796730170857777938 s25454.down (by decide) (by decide +kernel) (by decide)⟩

private def s25602 : PLift (exactAt 25602 = (2819,33848078)) :=
  ⟨wheelJump (n:=25594) 8 5 25601 17398 s25594.down (by decide) (by decide +kernel) (by decide)⟩

private def s25658 : PLift (exactAt 25658 = (2826,34027483)) :=
  ⟨wheelJump (n:=25602) 56 17338414105993885429893434880 7263647821745754420540372808979 3309526543641381577502465113115 s25602.down (by decide) (by decide +kernel) (by decide)⟩

private def s25976 : PLift (exactAt 25976 = (2857,34827908)) :=
  ⟨wheelJump (n:=25658) 318 8695371946000636734387730551453909750500332156244430304943028584116304796754166540413071077246198768426019696842471683858346220117804396371756605218207333615144877915374881 58971305695254288885073326558281549488721846333086511998614679946038814457590003332123649494729795610041132478048689961973483911948629331 44852526643338809465742192820526073710314578121869552918346498542611349633604172675814234585390136002271943408062177799490924250535729624 s25658.down (by decide) (by decide +kernel) (by decide)⟩

private def s26042 : PLift (exactAt 26042 = (2865,35035996)) :=
  ⟨wheelJump (n:=25976) 66 31154423023119502342416087210393641 209534498851153094884761716140343117 68740679934097014548812963800800520 s25976.down (by decide) (by decide +kernel) (by decide)⟩

private def s26108 : PLift (exactAt 26108 = (2869,35140338)) :=
  ⟨wheelJump (n:=26042) 66 425945467837584288264619605295158 463016126472490607 74225313970436875 s26042.down (by decide) (by decide +kernel) (by decide)⟩

private def s26358 : PLift (exactAt 26358 = (2896,35848603)) :=
  ⟨wheelJump (n:=26108) 250 25619467979109433480591984550436272230897127720034278162472922394203314029172043421199047864066092033200875456125618209958586124075008 203431503413402325730449118834548878527473644777915742996677402696200183439379069438736997222901724393581649179009145699 143208927555681985361729880825978580300758379437640982656209260310470365645276000261749284559183901807405313443160600108 s26108.down (by decide) (by decide +kernel) (by decide)⟩

private def s26450 : PLift (exactAt 26450 = (2906,36112717)) :=
  ⟨wheelJump (n:=26358) 92 38086193882847309200470655772067250707883951658005 165162922259237740896727432887336380606427029 118559710741520196198328005120457219622566220 s26358.down (by decide) (by decide +kernel) (by decide)⟩

private def s26634 : PLift (exactAt 26634 = (2920,36484333)) :=
  ⟨wheelJump (n:=26450) 184 125160466116665598551929911027565630974143835010300820527721157545394774499526471113915059345152 86201860030367540728680719923847928670416174042930826479444427 55022370227646690055505544186438034173298566454329214069567051 s26450.down (by decide) (by decide +kernel) (by decide)⟩

private def s26740 : PLift (exactAt 26740 = (2936,36911495)) :=
  ⟨wheelJump (n:=26634) 106 2722258935842876684157649274736625057800 66612894563119256983768552998713959482928836137115321076098440551604279 46206538303954036326044334697282672276907641952508342559451417249169177 s26634.down (by decide) (by decide +kernel) (by decide)⟩

private def s26778 : PLift (exactAt 26778 = (2938,36965031)) :=
  ⟨wheelJump (n:=26740) 38 1443691752871106309 716525743 304362311 s26740.down (by decide) (by decide +kernel) (by decide)⟩

private def s26988 : PLift (exactAt 26988 = (2960,37556567)) :=
  ⟨wheelJump (n:=26778) 210 3006375685723881582854983035375497536317771602618910838497731185411492981044137037950742628481950997095131643934 28200993558045924263963770374289917263604073396450773140223198405676451768940945616601164189870871 23960661140347737676956720519469486957382228785935363310118113733505805053273078305033382673657543 s26778.down (by decide) (by decide +kernel) (by decide)⟩

private def s27122 : PLift (exactAt 27122 = (2974,37935409)) :=
  ⟨wheelJump (n:=26988) 134 31962229971507230802290288538092429491689113489436935430372731140457234500 112879716731337894508662841989521623397484448937754237875740621 65529065824030418507592234423131086313945215805702167350750288 s26988.down (by decide) (by decide +kernel) (by decide)⟩

private def s27240 : PLift (exactAt 27240 = (2981,38125696)) :=
  ⟨wheelJump (n:=27122) 118 352401306959324690641980385332964709137811974128729421317632 10969199391045937275128278341077 8601746164309346588858727841910 s27122.down (by decide) (by decide +kernel) (by decide)⟩

private def s27408 : PLift (exactAt 27408 = (2995,38508058)) :=
  ⟨wheelJump (n:=27240) 168 4203873547074374591611299176986185324152060841328906340627879547406591886085498424052942080 128482020443653857403078850730697945025631941432122237503187777 46189895357777617110288695052176035616687485878391682719873177 s27240.down (by decide) (by decide +kernel) (by decide)⟩

private def s27504 : PLift (exactAt 27504 = (3004,38755115)) :=
  ⟨wheelJump (n:=27408) 96 19851628522196005539073851860102326984914443432371968 8850955767269940349750681127438267254489 7517178983423003617858726416285554859620 s27408.down (by decide) (by decide +kernel) (by decide)⟩

private def s27794 : PLift (exactAt 27794 = (3034,39585203)) :=
  ⟨wheelJump (n:=27504) 290 241654788237325162206089068067253404752716733899026562477087332877468720462231982501487156932507978494117056778819898760174904272606914249934267218206786816 18197745911337250626430624501125861284740108837663358118204261661735317978175644375150773092794648899043476153256752330968755638346391 16612057036843164859615253927165067832017538789633578587144921989680026603498502039033348142071094821713401367082505291902471078008432 s27504.down (by decide) (by decide +kernel) (by decide)⟩

private def s27886 : PLift (exactAt 27886 = (3043,39835662)) :=
  ⟨wheelJump (n:=27794) 92 2621213707670594762350994139735668526415872 10010264350657961487068638217310215092111 6204959500402799237905831933439300933158 s27794.down (by decide) (by decide +kernel) (by decide)⟩

private def s28028 : PLift (exactAt 28028 = (3058,40255031)) :=
  ⟨wheelJump (n:=27886) 142 95534512131226040944356024407927824162575392031231362791612905184712217383 4983900171634336007219381937704499671432901106387053685496844566047 2758249064738587162500189560855708378196357793681239749849092093435 s27886.down (by decide) (by decide +kernel) (by decide)⟩

private def s28182 : PLift (exactAt 28182 = (3072,40648441)) :=
  ⟨wheelJump (n:=28028) 154 68446093478109161350948314315145084293129760553267303815087041362050935334023923712 191441607025607968043986390854206626665506723272502466066000133 81809923541401014202758171632267694453971308580654993259720397 s28028.down (by decide) (by decide +kernel) (by decide)⟩

private def s28230 : PLift (exactAt 28230 = (3077,40789484)) :=
  ⟨wheelJump (n:=28182) 48 28337369467640783119104 17861063867127472461163 12568152017862898775322 s28182.down (by decide) (by decide +kernel) (by decide)⟩

private def s28268 : PLift (exactAt 28268 = (3077,40789484)) :=
  ⟨wheelJump (n:=28230) 38 800806230504115973 1 0 s28230.down (by decide) (by decide +kernel) (by decide)⟩

private def s28412 : PLift (exactAt 28412 = (3092,41214547)) :=
  ⟨wheelJump (n:=28268) 144 63606629152333670553274877020902485852652936752427718714497010049384185864 6101276646311569258500997339243872826328155499918433134241261320497 4772028466470985644409744330589417806180306377089667411787932729015 s28268.down (by decide) (by decide +kernel) (by decide)⟩

private def s28440 : PLift (exactAt 28440 = (3095,41299848)) :=
  ⟨wheelJump (n:=28412) 28 1388622 22987862447323 8148882613733 s28412.down (by decide) (by decide +kernel) (by decide)⟩

private def s28650 : PLift (exactAt 28650 = (3120,42013901)) :=
  ⟨wheelJump (n:=28440) 210 14137125468962850859774206213381499688770469512591787876958107560477357020663188526892129869993701152572705536 2481643655200967851661244377552301930624626121300991869947384627820221328136764985731565365914925388159220195849 913272522121663586024291980488168958142477314653017325006873635019360694833115212695367085589388164147887920563 s28440.down (by decide) (by decide +kernel) (by decide)⟩

private def s28808 : PLift (exactAt 28808 = (3137,42502224)) :=
  ⟨wheelJump (n:=28650) 158 311575206402398459267185463672419698502208072218139517703380921168617273658007617536 6171350125468952730794446866328573881626236063743939398239860384458354005163 148978148074997486101261220030819281991481746003873071557377912335164946982 s28650.down (by decide) (by decide +kernel) (by decide)⟩

private def s29032 : PLift (exactAt 29032 = (3158,43109587)) :=
  ⟨wheelJump (n:=28808) 224 19840543614906727981428994437964318048783913326540870294438577337826008803575727574268122916713012812394870603799 4850465039303914752820636501931926007625403611412497786810607484995945958975983690480469998039 4738101542271025739207013850254238173501123937560498781666510760403022945173437141790790034865 s28808.down (by decide) (by decide +kernel) (by decide)⟩

private def s29148 : PLift (exactAt 29148 = (3168,43400587)) :=
  ⟨wheelJump (n:=29032) 116 470782630154103932456684846879640458679507724459292099093248 435437977611282487972514914842720985822377191 13450551665481846670955513123075387366533970 s29032.down (by decide) (by decide +kernel) (by decide)⟩

private def s29210 : PLift (exactAt 29210 = (3176,43634067)) :=
  ⟨wheelJump (n:=29148) 62 713053500413147582908888121395 526352690095027185879097700499434561 100325909396660893865467153329674758 s29148.down (by decide) (by decide +kernel) (by decide)⟩

private def s29222 : PLift (exactAt 29222 = (3177,43663288)) :=
  ⟨wheelJump (n:=29210) 12 7745 29221 11747 s29210.down (by decide) (by decide +kernel) (by decide)⟩

private def s29414 : PLift (exactAt 29414 = (3196,44220559)) :=
  ⟨wheelJump (n:=29222) 192 4619473530741721194094637372010762259393143523857889954076939777761202214736237077454260489709184286725 7567094762702885363306216520708315137384544276557901281422621201470096408067968805001 3788714839618723269130602450962511767972288859841333837478419537575729143190207334691 s29222.down (by decide) (by decide +kernel) (by decide)⟩

private def s29474 : PLift (exactAt 29474 = (3202,44397217)) :=
  ⟨wheelJump (n:=29414) 60 124786885032873207397246734173707 651466285392240261185569193 282639106610836613455919332 s29414.down (by decide) (by decide +kernel) (by decide)⟩

private def s29684 : PLift (exactAt 29684 = (3221,44959472)) :=
  ⟨wheelJump (n:=29474) 210 19908595474186374398201142123863494640866493890133225013187415138999840065786376934039883280451362944619910397972 8961874772178244161996437382256596401810189849564203373614955136672954841857190262153 8699419160710326107655320785524110574926608370507914173091785682162575781989571316187 s29474.down (by decide) (by decide +kernel) (by decide)⟩

private def s29796 : PLift (exactAt 29796 = (3228,45167715)) :=
  ⟨wheelJump (n:=29684) 112 367801244855153215615419864290788865400239536725383711493 20620809620681082503924550555673 9551762549257094638088256084728 s29684.down (by decide) (by decide +kernel) (by decide)⟩

private def s30048 : PLift (exactAt 30048 = (3249,45795964)) :=
  ⟨wheelJump (n:=29796) 252 4375550045142175906475615643651052306045196508681875925609821789447228913078530849040832454708130441614344557378296691065307251217532969 9865883465103788905756009911285017039752812885356386192359801134171116725079422371902842446749 2437836624555004872359981112398996237059828338668294438915708447052059260430950973674188572255 s29796.down (by decide) (by decide +kernel) (by decide)⟩

private def s30178 : PLift (exactAt 30178 = (3263,46217554)) :=
  ⟨wheelJump (n:=30048) 130 134819479553770309609561606726829985530688078087973569668837546136651 504276285440324288568109941174600388324909121570397709715680733 143023944380962753946888755156567179703475589505907551025651793 s30048.down (by decide) (by decide +kernel) (by decide)⟩

private def s30560 : PLift (exactAt 30560 = (3300,47341329)) :=
  ⟨wheelJump (n:=30178) 382 341217023045238944950832756602660853277002337766420442816748644243316465744667987313720103127219460982797517447549256867142715710857790630276659492064834270118694500546925337757978179494419045827243092738099 7104718250922818723189588082679143561857616235350382793867709277995803101362300002634681631247908879447529581778077646232815797169091345506203777989476018057345215087 1961108149910515987409383051812273473027444289872664183183238883084862319910311245804307501956708624800271228526409317073950531463574861811464012291096361883942051231 s30178.down (by decide) (by decide +kernel) (by decide)⟩

private def s30854 : PLift (exactAt 30854 = (3327,48171020)) :=
  ⟨wheelJump (n:=30560) 294 724021632212909394213562818530486234294478399928454830616344397482779883652294541396315043219872632684808700760642122359843744423325137255366956317031794950 14584091151923708255547078846290655048426709238558236622485199096131496462111795667991725036372727747340545324782017143469 5018121271869883819281868684989171168277817649183815003558408165923991184999882772772082343106292534521104567012976742338 s30560.down (by decide) (by decide +kernel) (by decide)⟩

private def s30942 : PLift (exactAt 30942 = (3336,48449113)) :=
  ⟨wheelJump (n:=30854) 88 26552767664579844693686338868067530965021 25675925446227694932340819516581265737341 21349352958098631642847577289133029353039 s30854.down (by decide) (by decide +kernel) (by decide)⟩

private def s31152 : PLift (exactAt 31152 = (3355,49039212)) :=
  ⟨wheelJump (n:=30942) 210 11745616742927517322572880327697470702057262661914599312494417831340263938129650000074655194803012149644230661 22451149059425674077153233123808689729547023869731420723814033903080653195247905648737 18115985936970981242904068664049374515133749578117960956053701450622073189850664456561 s30942.down (by decide) (by decide +kernel) (by decide)⟩

private def s31268 : PLift (exactAt 31268 = (3371,49538632)) :=
  ⟨wheelJump (n:=31152) 116 131819136443565597322377249388270640102022452746001160929280 811952308773108440776498885948686386505045322887011626676836309284647077 342266661461081150444650297982605181314228165864011578974383422707485205 s31152.down (by decide) (by decide +kernel) (by decide)⟩

private def s31324 : PLift (exactAt 31324 = (3376,49695127)) :=
  ⟨wheelJump (n:=31268) 56 104274575116647508131972352 30036672494918706987031 13649239809518871513950 s31268.down (by decide) (by decide +kernel) (by decide)⟩

private def s31568 : PLift (exactAt 31568 = (3397,50355614)) :=
  ⟨wheelJump (n:=31324) 244 199860509689184766523890863744679977420553927884653092312085245394022182823575224950547969546953305802629020343159932899085936232448 28217321504120409050830065074633214596798324439751548379114469694249908393354516823029468217883 23719775465997145864300040274285470591989334239036169985589441965762576522553801996174208958083 s31324.down (by decide) (by decide +kernel) (by decide)⟩

private def s31602 : PLift (exactAt 31602 = (3400,50450371)) :=
  ⟨wheelJump (n:=31568) 34 9960029880385 31511571034459 5883442564470 s31568.down (by decide) (by decide +kernel) (by decide)⟩

private def s31706 : PLift (exactAt 31706 = (3409,50735270)) :=
  ⟨wheelJump (n:=31602) 104 1348423794286178548049312194005650068906652475825848325 31917902484363363426496997127358097158903 9739698175913866714869697317206618809918 s31602.down (by decide) (by decide +kernel) (by decide)⟩

private def s32084 : PLift (exactAt 32084 = (3443,51820112)) :=
  ⟨wheelJump (n:=31706) 378 459270310374135738153532592895016359167326633817182386491629556393417487176502536853852464473849796265715763327525776824263684077693746967484616734026603339753367745235590640678152130789931548651030802 1355400983368831048008496167728071276594423837496411189495733866659207524599028410749138035303912471036906264765368612777122568160675759012621715193960317 888282882024116357022777017031046554807413877246741761170180185055166963582722860684414725325063918777895071389124209319071385747196937350983842653779531 s31706.down (by decide) (by decide +kernel) (by decide)⟩

private def s32088 : PLift (exactAt 32088 = (3443,51820112)) :=
  ⟨wheelJump (n:=32084) 4 5 1 0 s32084.down (by decide) (by decide +kernel) (by decide)⟩

private def s32354 : PLift (exactAt 32354 = (3470,52690243)) :=
  ⟨wheelJump (n:=32088) 266 60978353553235954439933383074491862849566747385796827756935827150971732770052425267453089550617253238790693491784027373464123338788880481526016 52714290581880893432804536383266009504139472968881130625508742736824735015951617292503880966821611141166478664262781740089 42417882399186116951836240103397661877905166081207611956311608112431527411826261003396092885761289359028749972127668906840 s32088.down (by decide) (by decide +kernel) (by decide)⟩

private def s32370 : PLift (exactAt 32370 = (3473,52787334)) :=
  ⟨wheelJump (n:=32354) 16 6 33897927606973 20048143508996 s32354.down (by decide) (by decide +kernel) (by decide)⟩

private def s32470 : PLift (exactAt 32470 = (3484,53143891)) :=
  ⟨wheelJump (n:=32370) 100 7353584575165107046085486790688610184320006488064 41504692959062190494155903507602745590391376175827 24590364392183265741699179288711157954079049334358 s32370.down (by decide) (by decide +kernel) (by decide)⟩

private def s32604 : PLift (exactAt 32604 = (3499,53632004)) :=
  ⟨wheelJump (n:=32470) 134 31837917663595515746570753171114060302603601290536777798712810774256949001 48577190373115133871846553507628783554210522219301349096304258760147 39376392660928391519110660252086735529582604485116598508779823549083 s32470.down (by decide) (by decide +kernel) (by decide)⟩

private def s32790 : PLift (exactAt 32790 = (3516,54187885)) :=
  ⟨wheelJump (n:=32604) 186 1174096785760698730913164609507077616762665612887244063580206032867218481083309968050100764672 55853058084531928466414533684253760979898849781526796807780241397231776518777 19834170476674442683187679826013590558542812188725135235317535844263156534095 s32604.down (by decide) (by decide +kernel) (by decide)⟩

private def s32852 : PLift (exactAt 32852 = (3523,54417632)) :=
  ⟨wheelJump (n:=32790) 62 1074967708993686904127487219859461 41026284728802129679544719547861 19978790128842796570734672907657 s32790.down (by decide) (by decide +kernel) (by decide)⟩

private def s33234 : PLift (exactAt 33234 = (3561,55673506)) :=
  ⟨wheelJump (n:=32852) 382 27381988095721376570116365112595134394807696909153035740020854336835001123269175237417468225257595215466498879070026618898711101684948545580925725624354849389553208088167413537652467198804356350193962594718255109 5346816776473682319687779937769162341540307381398062131090067551504548553041011207015016014244808282605913056035382074693282298290618545009242414895480606770488276504369837 259159183935045206426798775449734172039849278233261112444166312577950494408872645966067478211047861711574236098479994504127536737143573274799986832018957125924380773432025 s32852.down (by decide) (by decide +kernel) (by decide)⟩

private def s33462 : PLift (exactAt 33462 = (3582,56374007)) :=
  ⟨wheelJump (n:=33234) 228 50674990229954844463309999368530702309470770739253963573154783271202792365038528513978615335171179002400271509615543829 97043393115724964882581768559628145906570728235983428933885886463604650177160230759151602440277 31640229160086036496817590935590275319426528665995502856203430138755900949943420618043653907564 s33234.down (by decide) (by decide +kernel) (by decide)⟩

private def s33470 : PLift (exactAt 33470 = (3583,56407476)) :=
  ⟨wheelJump (n:=33462) 8 54 33469 23561 s33462.down (by decide) (by decide +kernel) (by decide)⟩

private def s33564 : PLift (exactAt 33564 = (3592,56709131)) :=
  ⟨wheelJump (n:=33470) 94 103007664756388324304662297439827007197251895301 53383974417541021151192880307280731174439 16711128466505742218701260536953314421448 s33470.down (by decide) (by decide +kernel) (by decide)⟩

private def s33614 : PLift (exactAt 33614 = (3600,56977847)) :=
  ⟨wheelJump (n:=33564) 50 42501298345848281767168 1620421653689441022218332360085465473 1377021658989532999241970631510711214 s33564.down (by decide) (by decide +kernel) (by decide)⟩

private def s33616 : PLift (exactAt 33616 = (3600,56977847)) :=
  ⟨wheelJump (n:=33614) 2 0 1 0 s33614.down (by decide) (by decide +kernel) (by decide)⟩

private def s33740 : PLift (exactAt 33740 = (3612,57381815)) :=
  ⟨wheelJump (n:=33616) 124 544684505606520246433255650931847671192728313956607895240471216128 2118285336141618748733936987689798089286159785915578401 691574686958393419833686398611664225396934725765639226 s33616.down (by decide) (by decide +kernel) (by decide)⟩

private def s33998 : PLift (exactAt 33998 = (3638,58262037)) :=
  ⟨wheelJump (n:=33740) 258 1689195965730607441557227911797650267908913216759985755956922029090701709405499547582640269702835841570262740849557472391352615922357501972 5889303479311040715990530254341428870574318539203769069147978265862238287050343136645883018153116986610138636033648629 4429409672890287517550994328546537960340914822885457753685384626665289858143774913000120364086168435968929747485976173 s33740.down (by decide) (by decide +kernel) (by decide)⟩

private def s34314 : PLift (exactAt 34314 = (3667,59253296)) :=
  ⟨wheelJump (n:=33998) 316 4830671909627191422169209976534474474039904367376952453841216572863622577308176538867893525831085188436855091870856628300652680058857164954549752643902623783934719115072005 301883917341968055782326727236063511374490598984615073353489261313870878493342185819157774710917168012724202361484188317047670584931 248553603781031145737245164279946246966923653311140186114219800562254828483209655789121094239182859842777111936674375335593772678516 s33998.down (by decide) (by decide +kernel) (by decide)⟩

private def s34380 : PLift (exactAt 34380 = (3674,59493727)) :=
  ⟨wheelJump (n:=34314) 66 305662250980179396844826267025408 56395768764025976183003270112193 42107972320831487056052701721106 s34314.down (by decide) (by decide +kernel) (by decide)⟩

private def s34762 : PLift (exactAt 34762 = (3713,60842410)) :=
  ⟨wheelJump (n:=34380) 382 55357381437291726846450227336354184957693204814247301515614857285248771886446111602864991636335621224334576406707713195388133111364780502717660790575390153253466622150780572849352641609745459785895125271552 1034859341685614422823804704866060196953695561921289839421372090717451243181261987394561317427171903176336616276078485601282093024117888270231641422928581425502604494204736857409 884783980846962187882905045827307681028888107959636100230528000443920846776328025962805624063701305027480196342656604657619891176101158377729924601377262608741986616086935806804 s34380.down (by decide) (by decide +kernel) (by decide)⟩

private def s35144 : PLift (exactAt 35144 = (3747,62031352)) :=
  ⟨wheelJump (n:=34762) 382 18410576160910803769297128518592308767366329630012957804399024959046569077513284094064284684471823266131480878565478510526674305867043980172144929508515430887967126274549031383204655661667308424788521707329094912 30556380625834314679575802661618867564116781911390089348029734496921941251487069625743414314617343723061684178592222763824829369408025886941630637207125233 6293733426542506190280937764110178032145225646413621149603116643897738600960597217790688544798564954822458828110642536143984082733621481225865369195695353 s34762.down (by decide) (by decide +kernel) (by decide)⟩

private def s35526 : PLift (exactAt 35526 = (3781,63232838)) :=
  ⟨wheelJump (n:=35144) 382 98590026655512095437269225021518177928895129563302634128752127378723433645801623526190986935467477168197383626710241768894146085439336575350240305903878348810544562229806707970328081579204560946737446912 43660045513044470988396569809427798663820754542305012565589393280869144817957923612949666853573770955940621688406644855836544610594644476208649972529409657 42114536758353862011844983456959852045330111028171701398069843917120367580052575128093332452208708426321677654053321782758665805399580552652145535472329127 s35144.down (by decide) (by decide +kernel) (by decide)⟩

private def s35870 : PLift (exactAt 35870 = (3811,64303790)) :=
  ⟨wheelJump (n:=35526) 344 1631701558929853026435864726763312177752138972878342082178089775520874472598832363834599139426227933638148599603841210473029557005590996795751055319091554630855951055360252204191949258752 37965764394420191069078818985847527908585884317193909555454111910485449665494173676989691338042640024171229033293479506588042654120967071 23140416711056448704695101228561520293953215329055497966154396908380462419251477371377730098667655061014116747934277606934786062224759170 s35526.down (by decide) (by decide +kernel) (by decide)⟩

private def s35908 : PLift (exactAt 35908 = (3814,64411465)) :=
  ⟨wheelJump (n:=35870) 38 5536348766222 46236061873237 15718750485319 s35870.down (by decide) (by decide +kernel) (by decide)⟩

private def s35924 : PLift (exactAt 35924 = (3816,64483299)) :=
  ⟨wheelJump (n:=35908) 16 524362 1290030853 321008 s35908.down (by decide) (by decide +kernel) (by decide)⟩

private def s36008 : PLift (exactAt 36008 = (3825,64807074)) :=
  ⟨wheelJump (n:=35924) 84 10633925380184255675066076786361108754 100926791320335865221479621008368436161559 68444515869037576832634320728905253990044 s35924.down (by decide) (by decide +kernel) (by decide)⟩

private def s36290 : PLift (exactAt 36290 = (3850,65710663)) :=
  ⟨wheelJump (n:=36008) 282 70444593431498680356626096627765177156802816520407825939460504625992199435605475360016628251705302202286430385454370244743996684572143635344533652955463680 892778021575663117152919546550204840083502604364598249559514875179944358416615835776907615992935046279090297723417 247177358448931442285911590434297114279123030418707229469337877801706697258240573502814525567177854473217487213818 s36008.down (by decide) (by decide +kernel) (by decide)⟩

private def s36672 : PLift (exactAt 36672 = (3887,67060568)) :=
  ⟨wheelJump (n:=36290) 382 90884093053458589233230298518810038687049649999142828671258877286510888947435197853338212539293477488826795283218765122592184836382097182933723447903499286936828217943251631547631728120091754251961636945920 6275936523627656412401509216750725293840228649500040603662657778391606846538694874130896083016476913057716515922739943250016990062702582615671404685239175856545553973021 3716375377419374863098737788654513313714245489853878219564696164125095471401973957270102238002569393191946205596505532958768378046168687188843496073692886386366689339097 s36290.down (by decide) (by decide +kernel) (by decide)⟩

private def s36900 : PLift (exactAt 36900 = (3912,67980107)) :=
  ⟨wheelJump (n:=36672) 228 100889310613427813016000762655903513920437321289615338214272449762042359181192941664089781412248037215462169199652328445184 1382725310955955822240916447444578928879674425540027330350339051398062309051718773730580542691794043324435250260911 754828541021915402467359123714127217344340033180833371969029269804721935653607409203883401642512725521819323263823 s36672.down (by decide) (by decide +kernel) (by decide)⟩

private def s37054 : PLift (exactAt 37054 = (3929,68608606)) :=
  ⟨wheelJump (n:=36900) 154 237148547246579707383764788322954290528404872309620265740644934752173639967180288 450339976292422139735678762202494883070301319374532934243355600465056031725771 33696581303168775634797161508225880862267066653123061730162505211735309828814 s36900.down (by decide) (by decide +kernel) (by decide)⟩

private def s37202 : PLift (exactAt 37202 = (3942,69091387)) :=
  ⟨wheelJump (n:=37054) 148 694787934480911918450406094407532965398097749939335010472199968074946838921216 255554617501780815167326342554703151917903774429374504610853 48288989429781167472179798934656094797378705481327103434545 s37054.down (by decide) (by decide +kernel) (by decide)⟩

private def s37436 : PLift (exactAt 37436 = (3962,69837857)) :=
  ⟨wheelJump (n:=37202) 234 850118087136294899500960174227359959303883117988241990435316572832143770423233782424794536858351686235503329128942800449388302 27519229341021902996197333959781807358755840394477047957842726362602519022733264619827449207 713982717506937920748039206995449357237100233741725973802174633914978554492232013284814114 s37202.down (by decide) (by decide +kernel) (by decide)⟩

private def s37508 : PLift (exactAt 37508 = (3970,70137681)) :=
  ⟨wheelJump (n:=37436) 72 2785450186393077093024923662 3892338398601742230503625512437749937 3455869055614350299747979471882031278 s37436.down (by decide) (by decide +kernel) (by decide)⟩

private def s37818 : PLift (exactAt 37818 = (4000,71266907)) :=
  ⟨wheelJump (n:=37508) 310 22643786021197368295056392758126778195927544455369525941217514504639036462792579077084791804600550353442480829638085104649690395519375575163115351382467227001094895304704 186101308531886076118287984138080563476394554090345865337147854463054394951237986685093717717997936583717072954900534335537124971603860277 54921657223424306820219138839374058539377100335283917831860398901526889529251633635594999945418793052565804398578874941642463115789077888 s37508.down (by decide) (by decide +kernel) (by decide)⟩

private def s38200 : PLift (exactAt 38200 = (4032,72483297)) :=
  ⟨wheelJump (n:=37818) 382 451481096674460890206219125685651391916768361574386341728819810386793767066504122818620050648182216951386846330131422590966310691833865305015658621040058117278753330105293764808320386674607196321027576903197 360968320088485325594642198671904041946673820038604217890767242731516908851217230198822765669966216985854411449674915929530961078127361643539034767 71384826439500827913783312018388998393809420742527425149837274003780832002468357495409805400143777233275830095655144219567314771595544834066433889 s37818.down (by decide) (by decide +kernel) (by decide)⟩

private def s38582 : PLift (exactAt 38582 = (4064,73711245)) :=
  ⟨wheelJump (n:=38200) 382 6685652315114198250381063425862554571361760830838593978483418576732518072253782111310161471231516247863637506162848338863428130114501017200888560572754927509427242994025819726094859077017787090227251330563835136 488541328120808908537091634220829535493200593932167753395887336441382267960500885809990292236372899260503159839176978320236209026383065776899024201 441532756607189445627273346517744197483091181548130473967929872291581520489619947563209564504250067705171103614452185065811907835129692813174282929 s38200.down (by decide) (by decide +kernel) (by decide)⟩

private def s38964 : PLift (exactAt 38964 = (4104,75261947)) :=
  ⟨wheelJump (n:=38582) 382 7561851691838236218703539335276396821784433292930270798042476491007624945644618243029684896767521336587811243290396497684444764238161730679755316506441519917998378113699281034142727167518044592557865346930180119 3456731065568763330912720430216196896550913494498163344837386194278014805615069516196395921026786317872840406241907449030842913164056077701255127059710952943050091116755965615916970623 1546153135346670383742745154382412141298522620786402457832098561412677837221598042967747395734816007809082548539297783157991697927155591778353722951431000479730110423201565307522107573 s38582.down (by decide) (by decide +kernel) (by decide)⟩

private def s39192 : PLift (exactAt 39192 = (4126,76121893)) :=
  ⟨wheelJump (n:=38964) 228 746434841248741326477511399220569317900485932920943630550327196284155988414014197665728283778273088260403797629516382208 105938529027366815646316556553656606672184335900415696453537994500403530852036545725855051311867016381 92970726947802908853234877212295180731749552031172493085391610781439206759938669363187359050083357222 s38964.down (by decide) (by decide +kernel) (by decide)⟩

private def s39346 : PLift (exactAt 39346 = (4142,76750169)) :=
  ⟨wheelJump (n:=39192) 154 2047450648218229167606198693671475212769355791654343251653214189557102726640435209 31950860238874894448114524979091160903990978419798816343663379075678486249 28520127658197032300318085181802639859042774701752289990645076863757079005 s39192.down (by decide) (by decide +kernel) (by decide)⟩

private def s39410 : PLift (exactAt 39410 = (4149,77025828)) :=
  ⟨wheelJump (n:=39346) 64 6184438974873646108970372303625 146865129053949149382297560600741 102017668189956799369208078612473 s39346.down (by decide) (by decide +kernel) (by decide)⟩

private def s39728 : PLift (exactAt 39728 = (4176,78094403)) :=
  ⟨wheelJump (n:=39410) 318 4831777563349193043468006064475398620642164223837652141510464262431717136892644887292500613107971986475822821546342869546599500288508393860098438344268446745760918665625605 13517022880467676228616248303465135146353135058774261475036424425095014061330524895020744527495766694111049483070906943896989 13068495609597376844729885498065302279948453826460101348523601685905707771057419052278330553038963257236885188210792306470948 s39410.down (by decide) (by decide +kernel) (by decide)⟩

private def s40094 : PLift (exactAt 40094 = (4211,79491038)) :=
  ⟨wheelJump (n:=39728) 366 6877432219167450605081082031741609432475784621041411197878858067231342763861203189238693142521151552002079355262403418497413183274204079595313946722915614912200461432214456823059679190234157753499681 108510294254833556015869231918983352440084608249352120001817628379561326544212018008316697607269930440027305764304733100655049561749582206101103124401488778722401 24833836767833172583737056138248606252109521040614561858669555793128462420798821478519991477042990651003201341993019795045264892233766595973511231022424856592732 s39728.down (by decide) (by decide +kernel) (by decide)⟩

private def s40110 : PLift (exactAt 40110 = (4212,79531137)) :=
  ⟨wheelJump (n:=40094) 16 589874 40099 34285 s40094.down (by decide) (by decide +kernel) (by decide)⟩

private def s40492 : PLift (exactAt 40492 = (4244,80820257)) :=
  ⟨wheelJump (n:=40110) 382 11557916411666974950300890133967415391083151904674516306716246835691956986140746194998224822493420432686164736360109000269553914184377872166006848792576566470819593058883090752096929560756587162742614334118400 2314862309503428416532153938540762489043738089207882359301801055798558969091687175269666289401991838733907494994912963492577530856172305412142877017 617129825048991112576834970473757894158964096276389196372660031755298653817044185238662290249276011760559594382040301426736568301897389586420049873 s40110.down (by decide) (by decide +kernel) (by decide)⟩

private def s40824 : PLift (exactAt 40824 = (4274,82039921)) :=
  ⟨wheelJump (n:=40492) 332 1141182491399396615615343639619678831862038745259499520883671161175700598943480744398126182935149893403452306037832936969392488368417745737184258344196986427299561926786708275200 1877254516595335680356144194237879949147733684699039266472758013732145055813766270865945734043688395385194836646099759935041231967370208839 320061139498406075040480427293995667908920771862796993062249784679298822358753906456523380963281785572891131731641972413430817700437147351 s40492.down (by decide) (by decide +kernel) (by decide)⟩

private def s40874 : PLift (exactAt 40874 = (4280,82285007)) :=
  ⟨wheelJump (n:=40824) 50 51947040117882712240128 4645189299904860877760381317 4424441382166663113037377539 s40824.down (by decide) (by decide +kernel) (by decide)⟩

private def s41078 : PLift (exactAt 41078 = (4299,83063566)) :=
  ⟨wheelJump (n:=40874) 204 77548097743503551992577533572923067633253448589899962516064640856554615359169209955768850576658697747511115796 4347215805624343577932320951141777312460768541610509680095599799072673482429666948232001 1931536357369389799285748636532436457361856982306744405314490632091161144480443275098278 s40874.down (by decide) (by decide +kernel) (by decide)⟩

private def s41162 : PLift (exactAt 41162 = (4307,83392602)) :=
  ⟨wheelJump (n:=41078) 84 869732805849034670544170674674286276077181440 8188924472686901308432294983182072417 724832159040240494630487643210551446 s41078.down (by decide) (by decide +kernel) (by decide)⟩

private def s41256 : PLift (exactAt 41256 = (4319,83887102)) :=
  ⟨wheelJump (n:=41162) 94 34254380186372697768933026950862801635735766278 23978381059246886074720542980941842223589984871600513797 2600951103172260941604050913593326715481335613862087755 s41162.down (by decide) (by decide +kernel) (by decide)⟩

private def s41342 : PLift (exactAt 41342 = (4326,84176145)) :=
  ⟨wheelJump (n:=41256) 86 188398265179887329330392902400264730893195674880 204668045029676475413258172045353 157852306473931129918364972641396 s41256.down (by decide) (by decide +kernel) (by decide)⟩

private def s41638 : PLift (exactAt 41638 = (4355,85379714)) :=
  ⟨wheelJump (n:=41342) 296 7030263417794031306168816677096720709014507627049740978760608405456331228813598813698460678227067260672959717236339320892530563450651886506031154565023973900374 83963108637906564780025867285176041582758200103079092026707355163600745729269488412618937217356267718939291630016131995548008959755261 39513744803760750381870789378374724808346755138864714686086354404087416196027349077911864046444602955441603283957354490701196373649149 s41342.down (by decide) (by decide +kernel) (by decide)⟩

private def s41912 : PLift (exactAt 41912 = (4382,86507801)) :=
  ⟨wheelJump (n:=41638) 274 15608757823307817900597705666117835739869836941965401517700411651930382988497942231097011181299397563519364805112393433306784932406301057362165766 58398561700103273129730278910515658160873182838194680297216721221614740233710455886516233665841110284017908112265970142659057 3827161857818591504255455533327156090417974112511553652427496505530213576211084538543008808508154616399292564926861370102237 s41638.down (by decide) (by decide +kernel) (by decide)⟩

private def s42020 : PLift (exactAt 42020 = (4395,87053466)) :=
  ⟨wheelJump (n:=41912) 108 7927187089092153543863605948354315892152530831934803 1255377445304935640693449724650542838347729912155428976953297 1174873876573130683371732464451107573284848075985603892723366 s41912.down (by decide) (by decide +kernel) (by decide)⟩

private def s42188 : PLift (exactAt 42188 = (4410,87685153)) :=
  ⟨wheelJump (n:=42020) 168 682978103299484243799854521821652076577674842623722127304971096035353250296729241088 2323566772377949412417992748803692983076526562108632628330192446472249 396996080364719448489568106649005196028551106964940399398642696447294 s42020.down (by decide) (by decide +kernel) (by decide)⟩

private def s42402 : PLift (exactAt 42402 = (4432,88615621)) :=
  ⟨wheelJump (n:=42188) 214 2127708355788057194520922081595375680156483510309163726302916262142873856499300235886715472689149674194078576714711055 599959106148350688835283998016912409359185270696602435177926799337476291362693877295855845644381168531 454584852892228648465140328895520876848038387038621350321434576572823630489922134901965117189862799436 s42188.down (by decide) (by decide +kernel) (by decide)⟩

private def s42408 : PLift (exactAt 42408 = (4434,88700431)) :=
  ⟨wheelJump (n:=42402) 6 0 1798184021 1312551788 s42402.down (by decide) (by decide +kernel) (by decide)⟩

private def s42644 : PLift (exactAt 42644 = (4457,89678202)) :=
  ⟨wheelJump (n:=42408) 236 113851310262211089110772250861089066672841686557742482229120234402232320595085759845592225922167715994278312019674277938688 28556268479065811746798717080826553100319470789948893927700639460582526625147934600865938038538576886747929 11538575638866910345836453065382550608314443888375203524336283113815124631735281299613684977401039854258010 s42408.down (by decide) (by decide +kernel) (by decide)⟩

private def s42784 : PLift (exactAt 42784 = (4473,90361594)) :=
  ⟨wheelJump (n:=42644) 140 40264678001886469810103390804228783169285170631139843307499703436400556113925 122686349993993923938110179060516964564871453400275645794087448367757651969 11094669636254920818390367165282527272936293374586703995911624768917299772 s42644.down (by decide) (by decide +kernel) (by decide)⟩

private def s43166 : PLift (exactAt 43166 = (4508,91865315)) :=
  ⟨wheelJump (n:=42784) 382 2630323888035766711259254221607346825276459102989342742233884669154752347168792485443936132585469320624757742718005784539511133333496150817222632719928942277461128515817208983477575693325407594639211902682529792 1440204379655916218779218200161257741820592035732558448189131926817300807332951255475106974432781846080510998001798325809945578521708549381637353770103773841009183 147325437188929679223480779628194080508631649281682658408484118960650222598685398558735264123654604902076895140544370021318709292616352717161109421101510847947603 s42784.down (by decide) (by decide +kernel) (by decide)⟩

private def s43548 : PLift (exactAt 43548 = (4537,93122784)) :=
  ⟨wheelJump (n:=43166) 382 121403183959133858918585650854323464036471224244529404603750883916533196523628892234615256235255743640155211305940736062128414323055243804132750945706604536408552828602900649375183922930381826286093729803 299114898828204835166163762226814540041832374652710813349562431025242501299305646104771910362536973554736928228014354928179010254320753 86952780337819283081136917098316151610227810012355591572331137429135748791645774119248388888258278160288555930027891610725199523520985 s43166.down (by decide) (by decide +kernel) (by decide)⟩

private def s43892 : PLift (exactAt 43892 = (4568,94477783)) :=
  ⟨wheelJump (n:=43548) 344 5345160148205578511656405027607174228783519471465880043296484561358482948094066588909981762334331689108265723874518013262633985778503716559743222213438320050750570219519530738132529157 720879308190193891320693303934595759984189025937932054566298532213838820302160241779922934011100549668468720994364601984347286886350510758187513 396690563151971822920599744211739970352229972475655683964661592922909188589269892252420636130796205745712874987997997303301858846732318036079527 s43548.down (by decide) (by decide +kernel) (by decide)⟩

private def s43930 : PLift (exactAt 43930 = (4569,94521696)) :=
  ⟨wheelJump (n:=43892) 38 455727778655573253 43913 177 s43892.down (by decide) (by decide +kernel) (by decide)⟩

private def s43992 : PLift (exactAt 43992 = (4578,94917367)) :=
  ⟨wheelJump (n:=43930) 62 1856910058943833161370042466 613514836754603860321641234720671833614343 505756966094045154560962572827614494009878 s43930.down (by decide) (by decide +kernel) (by decide)⟩

private def s44270 : PLift (exactAt 44270 = (4608,96241407)) :=
  ⟨wheelJump (n:=43992) 278 97568601904558234984343508014436559207025857392670735395489129719261494847671451134705200347795196921861071364411238398297638249114622763925518 22048154780876891527360072439468295605873052849956757121751714718519385429152808220000588471147922549045693371943244725513171555281764807543 4693871742639633258781061724199621027875375909441956317010932584105163530875439103400398526267216030624114732399618981676365740016392101530 s43992.down (by decide) (by decide +kernel) (by decide)⟩

private def s44312 : PLift (exactAt 44312 = (4612,96418533)) :=
  ⟨wheelJump (n:=44270) 42 170541231232756580614144 3844937387376713611 3743226181690892715 s44270.down (by decide) (by decide +kernel) (by decide)⟩

private def s44520 : PLift (exactAt 44520 = (4627,97085082)) :=
  ⟨wheelJump (n:=44312) 208 54019883815806341254618211822966743456934804176454690903723000774223738903023375343205440102496895741561749259 5201237093333479555047764895296536408566482942194075705901944998051323 2473079336663192769464929022028979199644566345371501663605044791205461 s44312.down (by decide) (by decide +kernel) (by decide)⟩

private def s44694 : PLift (exactAt 44694 = (4645,97887964)) :=
  ⟨wheelJump (n:=44520) 174 42077015167999404233065301847359275049449067835942974821377421869764091170875403461016546181225 488450704915136883632302907911735027635686151481436576538484732404771859603324868821 30986739639085180026232027080584913499761099368380688666754796197314309813668300987 s44520.down (by decide) (by decide +kernel) (by decide)⟩

private def s45076 : PLift (exactAt 45076 = (4679,99413534)) :=
  ⟨wheelJump (n:=44694) 382 30196716737645801157636825551419069715134999969624345786871278019529565958580993881605328968029484911607856544831224880510043884711447434671458966015357027314399215958277534855659618293040517283509254356992 146679825498756524121632330492201590228767124318030443406147586613461049309480083820664895507232727756125230146172259299888468452256483195386398392908655078533 112714454944968303021261595002652418802769564190582660942814562664717369542047107945537819780728860223308544778853547275836770332380274908080866262188195854527 s44694.down (by decide) (by decide +kernel) (by decide)⟩

private def s45128 : PLift (exactAt 45128 = (4684,99639061)) :=
  ⟨wheelJump (n:=45076) 52 463512854652538331340288 186699200233325358654143 109842786036516005130330 s45076.down (by decide) (by decide +kernel) (by decide)⟩

private def s45344 : PLift (exactAt 45344 = (4706,100634535)) :=
  ⟨wheelJump (n:=45128) 216 3006409725815047219114106067783920574991473024349694288079328093158784854782014751767477197222647880735648646400 2650620071506901542107186210191957985367985784776214085581121136878061346573126729572114705719446797369 2409497895344342112404246162836544452556000183942611511585302077427980749069743364430334555884852171287 s45128.down (by decide) (by decide +kernel) (by decide)⟩

private def s45434 : PLift (exactAt 45434 = (4713,100952338)) :=
  ⟨wheelJump (n:=45344) 90 513811435995033159176869325738900801315301044804 397575147598048710110622258082217 207790581760436227526882759912795 s45344.down (by decide) (by decide +kernel) (by decide)⟩

private def s45458 : PLift (exactAt 45458 = (4714,100997777)) :=
  ⟨wheelJump (n:=45434) 24 1092029952 45439 4415 s45434.down (by decide) (by decide +kernel) (by decide)⟩

private def s45590 : PLift (exactAt 45590 = (4726,101544201)) :=
  ⟨wheelJump (n:=45458) 132 1052426456969565092714280975885607127513123170700221759968200161297670 79465873434991862467831435664101354400772045426592542413 57446458856290459780944905073168681480950151456196706633 s45458.down (by decide) (by decide +kernel) (by decide)⟩

private def s45840 : PLift (exactAt 45840 = (4748,102550131)) :=
  ⟨wheelJump (n:=45590) 250 7995225967251753357513624793356259807917628521017369903387824299137325971134978350046021549763514512707225147967930054245855453261004863 3335643576984738256227451036179753813324161855446330828257858761970634458990926701442164370657683573109 27290975883640807149701468741482178719389425781028150368587577628895702819329486520830772007581568763 s45590.down (by decide) (by decide +kernel) (by decide)⟩

private def s46222 : PLift (exactAt 46222 = (4781,104069462)) :=
  ⟨wheelJump (n:=45840) 382 281274673767077921947023920079910005740718742850487481957430091576838690150389690505097136769065255686755939687502042007072524672603815622948586538333349932516162539812516614021933297124033920428568417274112 7647620961326277607070812789065798719611776208250908564379518185983078005847336182041580803152403558028642486550921043469391378148733776587533882125044843 2164903095930287402939615339173534138270013902170597501916660240921497339053167342547339313168948929160878238155322184470726357972108685892427415153515696 s45840.down (by decide) (by decide +kernel) (by decide)⟩

private def s46604 : PLift (exactAt 46604 = (4816,105694225)) :=
  ⟨wheelJump (n:=46222) 382 4602659045512296910579742881815742336877470131947154437177206457067163371396150570016995456465051160267959888948382006557959177325196720558716476285468446545026584395220598757925576566244558734171224714200547336 21638362977087613552544016070689593825969233527730013157483502705609404719478316100031473842671620924793074914140725483533643176801058889862833490805739355543826861 15635432478742282479754947725188972837633860000474497923541391578661808047419848260113442267869762603952554481603137821329342064126805080099590225753584844349981405 s46222.down (by decide) (by decide +kernel) (by decide)⟩

private def s46986 : PLift (exactAt 46986 = (4849,107237728)) :=
  ⟨wheelJump (n:=46604) 382 26144500066319549614494796644118978660603411092297680792187570956887831205524173597112002040120347252241916797050355484655162768293408805331290542865758157911189940111782205524165228572391723931383709581061 12875272488186563993054259154986490373223263116047350289950734536943440867589697508261256548852775657965101871657811863346255319756062646613563175465885811 12566821968625740763402605943956854220500956047846293101337283215030152447065270509611519973576331503473137421694088673708946247356553111778551724281939184 s46604.down (by decide) (by decide +kernel) (by decide)⟩

private def s47368 : PLift (exactAt 47368 = (4884,108889207)) :=
  ⟨wheelJump (n:=46986) 382 7760458237889247599545771368553338855045587315312488832287402478718252163913101121318185397784411112132725879013503447379623588000310723540271265362849935992477043367487095344942491451024930767852221688184841 38294232132682948998647667548384045852637294529303957123757378653489007605797013776130651525264708157024809314732301151720392034901945294198655131020660222769564557 6351230480893090095095171812428156505889115899203571413545148981918311402655630390787145590723728974603683004630565519495438953137173495073049462802100366462235880 s46986.down (by decide) (by decide +kernel) (by decide)⟩

private def s47750 : PLift (exactAt 47750 = (4923,110744386)) :=
  ⟨wheelJump (n:=47368) 382 1972550965301948593807351966156699742764030031058268710229553638407451648409685523865938787761685952353974758350352250177058937125504727128963620865421521201112094084392577123972644679146495026981056452812080447 260303974914663927500870159680273381704722282793790039790787452429440091867343546141552941072182095131578337639952711850202543145135926932321689798037841372389691350394922883758650617 82481974065991869704703717983164531967206107516435261983325892481373842406545313326036823434819439098455653010784651851545606793285975167157410874359230019547482313124832175857852413 s47368.down (by decide) (by decide +kernel) (by decide)⟩

private def s48132 : PLift (exactAt 48132 = (4957,112374484)) :=
  ⟨wheelJump (n:=47750) 382 40131653875093939665301447798769870788832935612112465288004768255768133107416859871808709303481462890647883478026323400907670847745890870110388902302550962661553864918693212230452401306120715561592501195016 1396189834484446461775550883845621410680508239220603541812601598010176861688361208461216205800201737800550552428719704741670634409278864280795486006549798527137 249177687703075457373088528746284191149751735042971366447830130283615626227306291310016604714793652955153649298005083400785840295164699881824440094067577465278 s47750.down (by decide) (by decide +kernel) (by decide)⟩

private def s48464 : PLift (exactAt 48464 = (4984,113678761)) :=
  ⟨wheelJump (n:=48132) 332 1457765749010392146406312345837739727804445499202493980997645597528476706480056522840312042422661588000857039254938732369934511449300269133574699115507119281022034116442913182271 2938611218377385385555289169992035982200584445789569221707973418796196881953560830225487875651929164920577703048241377511324587 460507592108795906927350295980814423334953584035603516825062278028475851368921295936436909174676138023358074246552543717145754 s48132.down (by decide) (by decide +kernel) (by decide)⟩

private def s48514 : PLift (exactAt 48514 = (4990,113969669)) :=
  ⟨wheelJump (n:=48464) 50 21462083689972941878112291080 12990517430780126147233013323 12538868414530186394031101988 s48464.down (by decide) (by decide +kernel) (by decide)⟩

private def s48896 : PLift (exactAt 48896 = (5029,115869478)) :=
  ⟨wheelJump (n:=48514) 382 7705453564715009027204254621258404501615131513771947635770689632685051910722877395410251653783553885908695177820995461951284371514021515420591943543640633924056909163038438227855029933196333003461559115055109 657839921603483092538549086610972641114433555484685527040726148647238673383170465528807207699695084067469717235798828370047513929530663058674514483856556744965682451002845123033566819 223949510042560185285144182759407087174183670007102709047405019304447425684401718876873043633123529142566097156240729916739963973609222973086342551781068873780708112144839672468177125 s48514.down (by decide) (by decide +kernel) (by decide)⟩

private def s49278 : PLift (exactAt 49278 = (5064,117588031)) :=
  ⟨wheelJump (n:=48896) 382 70406750950134213533589611205806224292381111151366397595956403801970600605360884219263535963930986238093052081824930710998319121307851933628828784496659403630322381211375965110155152429478884697609806554933 154273275657058440388637853393107708415892095690913143498686445917275449692206360336487537546778793183428356543697708935671394548945766450854234527049740092991380243 25655663236626791731531899056646736350930647505806271331669565150339022574313267038222966513826401497243063378899087843061749070987042405153313210504438433226446868 s48896.down (by decide) (by decide +kernel) (by decide)⟩

private def s49660 : PLift (exactAt 49660 = (5099,119319216)) :=
  ⟨wheelJump (n:=49278) 382 10599870583552752727838585742232641278886320368809646929267473868462324256607569864607984379627801579151954038926822665869156930031023141017713231509590869850203066974435288794933092413460705291581913719047680 199345795882532946675802895945272156619161784642537022923742772796600052370339837902387244661262406230574515010305040150324222153862330532490552745731964222808511859 87416603609456703665663434869681302407470242037548509401587235669356821917072390192647891619513791748705316683427842600836430637370982845478204425226428294089304986 s49278.down (by decide) (by decide +kernel) (by decide)⟩

private def s49958 : PLift (exactAt 49958 = (5130,120863325)) :=
  ⟨wheelJump (n:=49660) 298 1211719164586201703489277642792737825106403969394543250660263338367415201010856861648662648399131057616318089912619650544583431165822229349642597486082394664468506 41379170814018246147055970947158066323485118618371648488782547941166807373286478843246306527640521446145580759463572164628199848486030290195923003 10641724879729398791369692193313686360661162088995622742606095533801669328400754064740312248813320600992174860854089945133179265131777905244890403 s49660.down (by decide) (by decide +kernel) (by decide)⟩

private def s50042 : PLift (exactAt 50042 = (5136,121163385)) :=
  ⟨wheelJump (n:=49958) 84 462539759225265058760972816448425779160998086679 15643754404882692684362795843 6326122027862367648295847271 s49958.down (by decide) (by decide +kernel) (by decide)⟩

private def s50424 : PLift (exactAt 50424 = (5175,123122228)) :=
  ⟨wheelJump (n:=50042) 382 316037142869621507657523218442201457589955021889633775520268924753999704820695718359251928151026289968843595047271062003684934186608306999349342152082135520395284805399324040801986861659533273567908933402624 2169794817348131310460832832319329569155008572979868407935292562942857836134082063207514706289247512119393184922692669703027584615129570204790552296636881212330085819045130697767676137 798561761490242080523664694556626439121001589106401352809251062582052704832487930703570412623774756067334628446124152553851093629862075735657218612655203740441143431700048167337414142 s50042.down (by decide) (by decide +kernel) (by decide)⟩

private def s50806 : PLift (exactAt 50806 = (5204,124590071)) :=
  ⟨wheelJump (n:=50424) 382 64301704231721292025191994870820873641556019796740799608048319963180763318341118324644397353968046584031729323340217258406543007039001180692488517461920310821929358314235199492101638872555398847358505633910377 26554608518726743418674450530972781372503696311920792897660743687962767607930538537943654265651452303417921648073334699329372357005305239 13735368875647958995227765982847736688232185069716960522904192128084164379978295628101161391834233441553475904737014357188202345649660733 s50424.down (by decide) (by decide +kernel) (by decide)⟩

private def s51188 : PLift (exactAt 51188 = (5236,126221685)) :=
  ⟨wheelJump (n:=50806) 382 10304392293402021519523237765800152352916819511490475722488052588228189847001123451919110961164419273390192417715547226064315460714111451727991709795446518660086404853779738469300002907733345337658379126703371 4354393588277922097910187614383012423669759675344111945413081050298452452234934040244842359936607654141797526490522685445288570667356180566765356972127 505137766973695758212591940526500428390998853491149609137851844625184881971130565242753698697599702518137606342201759853641566111950598449142936347545 s50806.down (by decide) (by decide +kernel) (by decide)⟩

private def s51204 : PLift (exactAt 51204 = (5240,126426477)) :=
  ⟨wheelJump (n:=51188) 16 0 6870873926536806337 4681301407148307201 s51188.down (by decide) (by decide +kernel) (by decide)⟩

private def s51570 : PLift (exactAt 51570 = (5277,128328182)) :=
  ⟨wheelJump (n:=51204) 366 26886729892600079021782697461356895951844685455868473970024243229649949953638177861711345088947013544801844145893323454016953349967944920374419534343359067109456323047967200574014629137838285793556 2017449804278996772481572816385384219413303764348397853780564316562605218464104982721821219449716063868255697458437119223206159533103641114279310073259638957862068600723794901 1569490714937198804533997690328965744968951486075670883928714881939256752869820025028535707742060618370612542716769799401612809857208021466883253810234530370088468054967415190 s51204.down (by decide) (by decide +kernel) (by decide)⟩

private def s51680 : PLift (exactAt 51680 = (5289,128947678)) :=
  ⟨wheelJump (n:=51570) 110 94164287656809873223321364335574581310796293054632690712582 358332360446588142495138667317259098901674562069279314113 227482288532574320670795960805507091265904366700689767547 s51570.down (by decide) (by decide +kernel) (by decide)⟩

private def s51952 : PLift (exactAt 51952 = (5315,130295072)) :=
  ⟨wheelJump (n:=51680) 272 196674113230973950180716422979687067709384861446912949352627021768363171055916726037874980542928182403931110996108517643588838526098605137282991360 378041959791813126439155294744191589577934024594570424176259927991896365704379469009344367023365475279116452354017892768481 207165020525933331791429486699068018877528881249543031604259574968299007400509329678970958639950217646097375963112757637736 s51680.down (by decide) (by decide +kernel) (by decide)⟩

private def s51972 : PLift (exactAt 51972 = (5316,130347043)) :=
  ⟨wheelJump (n:=51952) 20 5140229 51971 34702 s51952.down (by decide) (by decide +kernel) (by decide)⟩

private def s52104 : PLift (exactAt 52104 = (5328,130971469)) :=
  ⟨wheelJump (n:=51972) 132 180233143426548796129159343286214426533025872787518112309845367256317952 394089805809632469724812185454160115344208438150162673359 358583887060552584046265028835999172266824811526316823872 s51972.down (by decide) (by decide +kernel) (by decide)⟩

private def s52182 : PLift (exactAt 52182 = (5335,131336538)) :=
  ⟨wheelJump (n:=52104) 78 31155444948666597916057799745736501 1049392988624138180067182861549107 258324392358706372180886799960645 s52104.down (by decide) (by decide +kernel) (by decide)⟩

private def s52238 : PLift (exactAt 52238 = (5340,131597571)) :=
  ⟨wheelJump (n:=52182) 56 2802290769665225716817464064 387817037985713038972937 326087198461354187345766 s52182.down (by decide) (by decide +kernel) (by decide)⟩

private def s52334 : PLift (exactAt 52334 = (5349,132068114)) :=
  ⟨wheelJump (n:=52238) 96 2785512509378745610215520738725515924647589375822005804 2918843562806263511680703926956673514672507 303734296559498505652425209463674856942401 s52238.down (by decide) (by decide +kernel) (by decide)⟩

private def s52716 : PLift (exactAt 52716 = (5381,133749406)) :=
  ⟨wheelJump (n:=52334) 382 5740891727674555650149401980451700493099129501043603658346473060042891479748912170694513964095433743730769082645162340106536625276646380512789753736835483982897049454459647269495933966412490266206603363 11369783788328561622547923274252122852477179328133976001568361033139001726098930986929180775763783749938511822264288844522509053648227596130063337507261 4904533859134401244980118673938733525508878395773276234585518121091581902038503671677112378558779086278005306831714586460976658931816776346168849860159 s52334.down (by decide) (by decide +kernel) (by decide)⟩

private def s52904 : PLift (exactAt 52904 = (5399,134700092)) :=
  ⟨wheelJump (n:=52716) 188 3522242622236102416331208487387571062643253146206704495361659940570398581973155061228603072422348032 10227214347512199103252031080883735299552404505712058601755919458453990581990518506517 3601186695896063116846375901445216829518993051866919070139604024922612418552192433498 s52716.down (by decide) (by decide +kernel) (by decide)⟩

private def s53098 : PLift (exactAt 53098 = (5417,135654272)) :=
  ⟨wheelJump (n:=52904) 194 450564348765559595179602203262804892932562168854784127522056678186960287430346062311436400479839 10925368975606619667845379049439500823194738027224527269714432480838115655667168617763 1971428510790775826245540061867842326579854859664846036476876048447387103306234121295 s52904.down (by decide) (by decide +kernel) (by decide)⟩

private def s53480 : PLift (exactAt 53480 = (5452,137519095)) :=
  ⟨wheelJump (n:=53098) 382 33415858680788616093045957713566880437440058159672078781531470704231730166605010132112573449852822670276098072432243042498683361769757932410702637552124241066603155772543788543319623250681196458116963111731214 2690926847713558801844961209751563036536772931108655274333662043555865541161390513836968072947851254386009401466943379484674876960383844346514602812823239826647654681 1438604480927572793113477141717154973989191165988907914585613486669091374051947371690520605946845211011246931410715240579227517221191116641872923482607474169092566987 s53098.down (by decide) (by decide +kernel) (by decide)⟩

private def s53862 : PLift (exactAt 53862 = (5487,139397906)) :=
  ⟨wheelJump (n:=53480) 382 844394609958639325425337657167395840713252191146419738126101730839726119533096514845333751076534448497496157379123483434979944391077173274448110969120335100760470106982722001809557015327309359024319527 3495407711041489279142458355568799530489920288537023541819348312616639265605234217592408386669915222327021247795727172607658672134018967317499090146153484531957490993 1935521708292326691123947517929749445605017687297587394375265949177024846802648454819973784042648162448231678906628877176738973011012336878580892574417601617211279695 s53480.down (by decide) (by decide +kernel) (by decide)⟩

private def s54244 : PLift (exactAt 54244 = (5518,141072867)) :=
  ⟨wheelJump (n:=53862) 382 1690507770254972039057151696504513131371716077664305817818155378712183446239980985094502389872887103232958816286671346035721277094131582745127621060595379976816030500498337172057320366735214542560636154038912286 515119822596773190343100857301297221546093625369113232831297341758256576979948732934436227236739837571471578369511675072377501304571802512079455827 294315575071764018037715097544303924294014817255488954714329950126606924433787302901550209547998760746500451372430999231565580892818917837384061615 s53862.down (by decide) (by decide +kernel) (by decide)⟩

private def s54288 : PLift (exactAt 54288 = (5522,141289951)) :=
  ⟨wheelJump (n:=54244) 44 166597157437406511112 8675035179026276981 4413875399646538017 s54244.down (by decide) (by decide +kernel) (by decide)⟩

private def s54626 : PLift (exactAt 54626 = (5559,143304976)) :=
  ⟨wheelJump (n:=54288) 338 398353886384063921384746596597452799038207124982568505649668940777170703538264840993826743895599921064329076482898948346035094184927025442494329391116433503120362441381279821684146292 17174649872417948389196547405104768138596170337778712653398165584798373153720371741558427840932167466605735518721273924057837022604739903797228419556322576309979888290288490313 13879199090969155434137804543411822247892188890981270850091476924075067575794435183042168622004846272599691464687520246492434252007232596532215123601619205669995580747646875718 s54288.down (by decide) (by decide +kernel) (by decide)⟩

private def s55008 : PLift (exactAt 55008 = (5591,145059096)) :=
  ⟨wheelJump (n:=54626) 382 10856735990473085483732891353321666161073559442562040846879756410851630205653949504425381144773992587773913807538420222209318730333429810278785393163541694796991446018411532992369255104220332247711996943408627712 44163970483738945489127818203186758645697273009820930045396514532443650989759919425821724832448173026209010494662064850694066128236762762319185031057161 21694341234929004136394684333945008660924702367817385669919107640862953732238579094478798677304169046947641534147615156705767678093025384441915718433620 s54626.down (by decide) (by decide +kernel) (by decide)⟩

private def s55390 : PLift (exactAt 55390 = (5625,146935862)) :=
  ⟨wheelJump (n:=55008) 382 240792897751818583172371796917792662059750459420873299728846675301873359385003537049763243354723697254129097637427915690691924400252417257492423294377268788667009039795993949668199038639906848470930533913088 168124348236456401048866090827650806670324987218166285246535410403586957634827313962598518782190416439217925892271466661676446448836700573356095540813924022106221 59497379916967859836562792665553911764245226263633693039397837160028338372867816321938708383610525254713185004682816291876773572138899303416473279644610300694974 s55008.down (by decide) (by decide +kernel) (by decide)⟩

private def s55772 : PLift (exactAt 55772 = (5658,148770495)) :=
  ⟨wheelJump (n:=55390) 382 6903953575489693129170114358066767795350794027780030254136310300157500574216896213451331375876045253240602403751427229611375262994270076211694979061498815854791360937874225364894001463344091306962774706565943046 3856025420282335297644468565346454071133860572186436305867135667899174692303869445967688617209680252081558798058210722439148952010964111915052201288775075209 2613607479151070922250022884407037517019807425393867667133799494155714267203119165046612779815164181027452905691738527181946608506593267140123653398704343553 s55390.down (by decide) (by decide +kernel) (by decide)⟩

private def s56154 : PLift (exactAt 56154 = (5697,150952506)) :=
  ⟨wheelJump (n:=55772) 382 38136040763935960697356631410772050730158825759534205520023866448037337564524819613284511306616230351114931874559556991281479139614783133635676204727782900790499261078185209499500623170615265159009906591533106440 145836472527728581283077617540869600947999485627841708026484735704689278114950745164064582382420544757955976960509359793058069965790017898712477404064975960474661688016849299422594714513 115092056680498379855154044610647462490378876364368714641947797542571552290370529043503992434483230846491798837646609840579163595632544139991062926420077550501775772853479825383389216503 s55772.down (by decide) (by decide +kernel) (by decide)⟩

private def s56536 : PLift (exactAt 56536 = (5735,153094574)) :=
  ⟨wheelJump (n:=56154) 382 1071648244067375504123123242909428417319161685559162970569413330772348971307047139605052020986702000833598158715429065108605220440010900190298057501784289090991029828989332500674158719451269321052913708 3466178641991684817290611362681873462006646049933389996054282506810297698153174398267822647505594482433067049419256331881932184111543673303848228758234454624045267496305136279413059 2010285400976508207218006278622416218735750296486404400439515544083436103091410954988608464370640622640778675964561202393319944768676315960068307624763768603315331338969043955372264 s56154.down (by decide) (by decide +kernel) (by decide)⟩

private def s56822 : PLift (exactAt 56822 = (5762,154625399)) :=
  ⟨wheelJump (n:=56536) 286 66032594289782376300966818145149198836133217291737098929313145583602672939047929051800133966645546984099526381218934376258281394584153414638239750 221899493500106690506734596419587004134727837521228625371581293314567256675472281931101996981602310951715252483651716753571540443 36532050354902129167015416669354433966939381144418173108667691705741272831823751853517773356367379148760241655456847906421172007 s56536.down (by decide) (by decide +kernel) (by decide)⟩

private def s56918 : PLift (exactAt 56918 = (5771,155137300)) :=
  ⟨wheelJump (n:=56822) 96 178405962008923314248381084481573052087601152 6230038638134379053716807431840235193421269 498911715309071741556520681386271972608097 s56822.down (by decide) (by decide +kernel) (by decide)⟩

private def s57204 : PLift (exactAt 57204 = (5802,156906259)) :=
  ⟨wheelJump (n:=56918) 286 78945174402936090954013891375855134418463066918996331571128361006372854803071037113231427462157919316490091205798152250247028938709933196248354760650471636992 2799121169519310186819112669553500634043174247213628464906976414638776583954322407153990223330599608364066846701192241017473302391332948795703376889 1176867327011967737719567284182629360673387874183427971588455482998660486616279872221401681468452534683472197956156239922698691780429496179228198900 s56918.down (by decide) (by decide +kernel) (by decide)⟩

private def s57300 : PLift (exactAt 57300 = (5811,157421564)) :=
  ⟨wheelJump (n:=57204) 96 7370953806750980360648657971711668161238599208457 6612966375664394965209252497559540776744533 2457434309944061371270685754361956282849537 s57204.down (by decide) (by decide +kernel) (by decide)⟩

private def s57682 : PLift (exactAt 57682 = (5842,159203827)) :=
  ⟨wheelJump (n:=57300) 382 342098822638868873133483906081170717202677235431502286873773720604566983300471642725011317054994910850370719937214522858948144202052421597823278998725071485737880549921439383900271195646214192088659084118016 3530904208629196704168151697609353016126259896860180686412175015639943745399159013783219000457679656179750514946598060880832602481311865473440279213 1395768027031978245537056098722892081459310716049568595910520473305181536579572879807172493331834961285450882379043853082551040887538368076695121541 s57300.down (by decide) (by decide +kernel) (by decide)⟩

private def s58064 : PLift (exactAt 58064 = (5880,161402697)) :=
  ⟨wheelJump (n:=57682) 382 4931377407720513340874802574482334895610288684709951496198332494965011819869563614492773282048457564383512372554207918585159638203748488871985028253027873546787069235348571489033108727728753212110889427854622738 9370721755855016860902043169568595465971728714686255530121654239510511936932607514111033405887633514067271076935760945981671978099531784964669891067671003389246375684529017830013549 6203478311635190932140470789055507697688430976830283680293836494181655358082290221149527699032760324233262952316141517429623081815087914052875922855467443728144034452624587979508294 s57682.down (by decide) (by decide +kernel) (by decide)⟩

private def s58446 : PLift (exactAt 58446 = (5918,163616583)) :=
  ⟨wheelJump (n:=58064) 382 685849051405902046225725207162585725283871028804568806296638568373009801599176831049789724757951753334746655984259561815090494286873219999793507491772818275024015397963063652514839704825842191952336913664 12136441670200639893960397433118123364701203740621842807239550645321157533500657149564657389468099274038129876604773351618761517164860365578131509657619797146503019775203723995742633 249385309495785385593850681689093547563196172039559875222557509099051700422994236108841653674696335398509588751928861564951636030082823231008637264900474115863702087582322814632203 s58064.down (by decide) (by decide +kernel) (by decide)⟩

private def s58828 : PLift (exactAt 58828 = (5948,165375607)) :=
  ⟨wheelJump (n:=58446) 382 37568344689063652545878120050480743698730653206878544040987479585034768725822867281365037073336833534450410565779675118242501778256666535956866084169931683112537064585875403996976390737016530830168832855769193 110788673873320675035903375514749889131021037284560487596009506377032425955752079565362376613121787175481150421681799514600910032640887562724919 97919635021289005312102665673505777292507640223392551295335556462538527433480535195379604555308497406879612260632868170319942035529588827471902 s58446.down (by decide) (by decide +kernel) (by decide)⟩

private def s59210 : PLift (exactAt 59210 = (5987,167678008)) :=
  ⟨wheelJump (n:=58828) 382 46362091450984776239554665751253093603528940853437479239168048806587621855847764781749286991491866082824709037399787483556427043282381884198236706110097180274051626992906751569003275614073870101838740880621612 1184440439090377344500261879970928875172540383313356885615148207700669892996771264923774705924979958518230602646561500880126110519200394826468860328786411780459502010157695176820521185423 120347742656650563213561344753592521839769370391820909992007731265739651958571668227978463043974156302124708813643789525715835540247227040710460578433066493563337662948233419272313993734 s58828.down (by decide) (by decide +kernel) (by decide)⟩

private def s59592 : PLift (exactAt 59592 = (6023,169816408)) :=
  ⟨wheelJump (n:=59210) 382 97979483757178131519007409684031352095258081104779244291188693371701527700048876699359344359914997187756945913904721925980789484551961805972566347546802000876960188261882688459572351616146663870090313728 7182697978971462044057278131630108220426806311016455992073111613714381666568485960813472406000564275837782162061983981091651971217874815111048789224602221507213518699783541 3360649773014286372147051718658335038777694740930324465695246332488903762260302105540916749298459827838051134507294882376977219235993915959101514463645966951644912950080104 s59210.down (by decide) (by decide +kernel) (by decide)⟩

private def s59974 : PLift (exactAt 59974 = (6055,171728758)) :=
  ⟨wheelJump (n:=59592) 382 38566524003076572045380893850273518267895288940845022727750965540034617247988275415627860429502904515104578307365749258555277606917885081314702533867589001372616141321138220489081915546984357512660980380016139 700379650445726442202213863553286914383415396393631842806115460184302428556806207711984058627148535726214246036120879688183293897089982739149662467818179 362731406464916177559165872186208166466609012025764799283921496494564608313233607201079654595232425457579050927200648374508959823167046382303198593941073 s59592.down (by decide) (by decide +kernel) (by decide)⟩

private def s60344 : PLift (exactAt 60344 = (6089,173774168)) :=
  ⟨wheelJump (n:=59974) 370 803416876201694507383841819266909029855720220789197337415151031836324209622773550769874546794093473382180720850466004106233322513404791025386754421752182461420128540488911733434823923880116770395059585042 3134920672842882199984415467618861128451283266397581333284883129199016622467590535091669876825030965850657459204419350688019622914715524584550918043373189082178917 1649279752463976850095608223236144033977067030666959118762429699717383746708848661240548715441135745117978785102523232184860947955890099965371918062693261781530446 s59974.down (by decide) (by decide +kernel) (by decide)⟩

private def s60356 : PLift (exactAt 60356 = (6090,173834521)) :=
  ⟨wheelJump (n:=60344) 12 14 60353 39310 s60344.down (by decide) (by decide +kernel) (by decide)⟩

private def s60738 : PLift (exactAt 60738 = (6123,175833468)) :=
  ⟨wheelJump (n:=60356) 382 25083813514694307587720546015206761389104874177914726969282322225199633825620147831940859559668571786146982787175708191731123448300664691351624031993304056188008084934430561542924040690320040419965943416838 65382022014773140609802877787386900337446639019459764525229204858748338995971826393761950614623983016493875304212872929661834447079775204365663599209359523047 5943907028005960394736505920264692190228823625594012780049289923571393246958832897849853718941883129025556389098328823996273557127266614201061154376109987150 s60356.down (by decide) (by decide +kernel) (by decide)⟩

private def s61120 : PLift (exactAt 61120 = (6154,177721903)) :=
  ⟨wheelJump (n:=60738) 382 217541099368753953567213854466259333121435055639896129357286750367346003178323433786358239434501799357185482720171668429267297910546744772110037133649594044475441043749069465282581122151024721238897919497 21229126113264664913519284285075234602427987487693788323204172211880492216401722809510306902510837015585146946040100009394300260329644059442727472637 16165746484427366480245992952522293654743474530529656493744884928805418862762888464600334191982261942400083089878585109497559023883820348112426280664 s60738.down (by decide) (by decide +kernel) (by decide)⟩

private def s61502 : PLift (exactAt 61502 = (6186,179684179)) :=
  ⟨wheelJump (n:=61120) 382 435276285984781782653792448926790176203251187702387262637913327685718458183255670278118786180164071275167022847689124296873006699820649265302152123334559780019805397069511810985607704799471817735791659563010558208 1597713653049259544365947231626762907695906885268483462436277569897931227798364457633564396952196884012379394762774639825786515936760794745514718468610157 1527963654664306333024691386121069925633223221323324923496668306983817518481465426670418986380347223762742499806887744545881402308158743351546354251700781 s61120.down (by decide) (by decide +kernel) (by decide)⟩

private def s61884 : PLift (exactAt 61884 = (6222,181904525)) :=
  ⟨wheelJump (n:=61502) 382 11558327307292769184541954131821911850448208643822705146214119559004608547793924359954313841994524666386448436276605664084803928114869194984447674859658111009319954497200986681298739765534905163779210408624128 27811817815809367428118706198929437823595144044056770291445428713465782083649960089778305377334825171654287594064567533072188205987095985866778675128306905690891216652365503 15770222417588368344893438706466567020563030019913735197617272871402295722285184009623158406014714816277632069903615200420026293624216413511441440064245310776637808284163667 s61502.down (by decide) (by decide +kernel) (by decide)⟩

private def s61934 : PLift (exactAt 61934 = (6225,182090294)) :=
  ⟨wheelJump (n:=61884) 50 9671572951975481089269091 237441128676919 211759600948054 s61884.down (by decide) (by decide +kernel) (by decide)⟩

private def s62266 : PLift (exactAt 62266 = (6256,184015011)) :=
  ⟨wheelJump (n:=61934) 332 146579378067438245036629855685239716365870994786075166042277393322402177012180846868350907553057435009799628596072217349654780619228867481512554775229623090668249451720869970709368 38295467116325808238690639672662748206584521338489104243773957162840806503043085603899915815063466124326501082606932312796767659802080200966915348639 32095570944250949618194760541158303046470288442152026614053977822269408490346207039723529858471262798170159668779978983583908437296096017293766810973 s61934.down (by decide) (by decide +kernel) (by decide)⟩

private def s62648 : PLift (exactAt 62648 = (6289,186076402)) :=
  ⟨wheelJump (n:=62266) 382 1995666794680743344577295223821142198299189716733348752212496663597266723630446420031674598275326809749695770188160004067888801427272312837318758231061247697133259237284341651962241352291088081758759090265269283 180429905562760881816062382514576513764434048614224109007958291010174463508816291647636343413261711728448037168431672692158763747984683100226143335842153008019 76876860021316088990364692125164471568645355928502850677955876301759623387714723671940203585176524117853122638938409891993321584638970001106522018859948644379 s62266.down (by decide) (by decide +kernel) (by decide)⟩

private def s63030 : PLift (exactAt 63030 = (6321,188087386)) :=
  ⟨wheelJump (n:=62648) 382 45247166865657525995036324062337747369067874717022115014766232893722564655358974172288707014397078089155019646204899711292207933536643486661941965163277986845359033895639744107678821221873601039007158894607 3501507452108933226552171148246019940190360319855127152866224059659342412307112239757002755671614788080799313622672731060143306916091304592887813957730121 2106051552072039661197493664304458761336690918962621726352185764210958831162299477463651682854635515244085465535586170800684553233263117324548211543990396 s62648.down (by decide) (by decide +kernel) (by decide)⟩

private def s63412 : PLift (exactAt 63412 = (6355,190237546)) :=
  ⟨wheelJump (n:=63030) 382 104066507875496650310761496011589705924464737152364556973370232803248731923649246373645055175109672938995020415931722894064191990317415820065054169971856003585551676521740736444723217306346937532864620726126080 17127651022067084887586013459576510182949400817661713020242682261265920256800106978200715165689071629436669161151614612196700509979344043577154394705387737448948543 3785516502985736880260412294972407583017523379108114599460652132681248889506355809846180216338576423213438126451764741379937151684131836090067424516625497519819495 s63030.down (by decide) (by decide +kernel) (by decide)⟩

private def s63720 : PLift (exactAt 63720 = (6390,192462749)) :=
  ⟨wheelJump (n:=63412) 308 345516596582911649365329211859352258133519700880117871684172552892019802105840282827472944192003268040962580275421047429855822020804271338872089080840648787459571712 1304789010091559040204457702614917400292331307351600096568770917470789027227143011490843822805192623319896493141474866171089495857273765714825299938374239848928713214561 799859055545336337551609463129770637801874714323218543457689909351290185245632968575219306822399321974271833345305901094264519124146161876587836668563079284299380563595 s63412.down (by decide) (by decide +kernel) (by decide)⟩

private def s63794 : PLift (exactAt 63794 = (6397,192909064)) :=
  ⟨wheelJump (n:=63720) 74 586730416549634236655985046365680128 4283550675457579947804007152521593 1163061558727881769076812220175410 s63720.down (by decide) (by decide +kernel) (by decide)⟩

private def s64176 : PLift (exactAt 64176 = (6428,194892399)) :=
  ⟨wheelJump (n:=63794) 382 25885699413563853634665206693959047287921121883041527708003197310524856461584689071332771319888433153146944420383757604289332254026964319010962713764501779661795716748276346207024990507028234793727383568449 97060585338673754084353197829975401351492182755763891233087292122009850208727226566163129127971562019633738745911643295457778978442151024805800812541 58476138055010481982580513409925137309094089275394103605045531904106598403111011870305006631363882835545665419055075166577223006206817313543275420818 s63794.down (by decide) (by decide +kernel) (by decide)⟩

private def s64558 : PLift (exactAt 64558 = (6455,196629968)) :=
  ⟨wheelJump (n:=64176) 382 10321124512861886725650679874413003387929895757617966058484069234748387412575292955915795424182054277950667076341777046014638601877233807597609741995045615886365615000194547546529881694548247749950238852384270 6785752775478660496113559695031667721151891308714453673582520913059535084307210017999757411522212019435574795015163878085654954763 418787005783840295909209198386272450660945520704943093778390664868322218989844424389720840921101525698163742377777588347301342988 s64176.down (by decide) (by decide +kernel) (by decide)⟩

private def s64940 : PLift (exactAt 64940 = (6490,198896095)) :=
  ⟨wheelJump (n:=64558) 382 6491294724166994277144875691124309395113852893225531317397494267343655487806206058278883244425166078767803633423748652529847717460367531530417015197083999830310919618095085255675112300652315413674152415330309 2469112740403419720461276126819955937193103774982179958534633335832321301187319755686791938166924652173026904609582756026923146749785331549554651823604729581769419412981 1237523097001657823398447469957407519128254353089130701425998867597224237377562453796289420740606014031582228896271742108729646689272495432615177154646479367558311457237 s64558.down (by decide) (by decide +kernel) (by decide)⟩

private def s65322 : PLift (exactAt 65322 = (6524,201110571)) :=
  ⟨wheelJump (n:=64940) 382 208026182707122879929258814100265597520242378271728549841191104449084226636056779397272364177674851475811811447649312501055355892133629388125890019844296471241758285888723901340335657761098637210970390279474 46656631178980962120377530551951013406797414070991073554826403917284282666462519267409107958361308355043916535673840452220016953605867487016222555304324737890715567 43815578422110813556004534445151489336626011564553163424557923902164425195469687824622108792397220643647433387422833640515246396338755595323914267763905819832490569 s64940.down (by decide) (by decide +kernel) (by decide)⟩

private def s65704 : PLift (exactAt 65704 = (6563,203665930)) :=
  ⟨wheelJump (n:=65322) 382 446582205290597666802180124184689530540018803588252701887831100320135600855391805073149747936268036590229521917771426083704681223418984168763919408175127944483572835179137486850081245911973355778820249288704 69036809752512350879981413524907763617884382101468226187958639636113698127528025300988245326009936832134095039350830804176528367428982642818248611195244775475840689940274796853455421575609 31279202710060328710936613983926666750592335830291510773884777192552686031348076274516738877433818896410404287651399780098200510803319046912244950290177128837836464862190507224235500889049 s65322.down (by decide) (by decide +kernel) (by decide)⟩

private def s66086 : PLift (exactAt 66086 = (6598,205972037)) :=
  ⟨wheelJump (n:=65704) 382 30196716744441286645584302279814747348823062928194439895547746609645263959834991959043382628135799507568917266261906630025223521961016563135801620267272498318820919873554271193437674755414590443231211686656 4553818001343290739687643523750450678070076524623875447257828530148593525240732838049727597001803374886567025344389139401851562542481955851521985747432974823251226482397 4528836080075136453838692432255415942594993497840822855452475113223956951636845735525666480938149231140918386897366227397499184059176112670845991286233033566606160236092 s65704.down (by decide) (by decide +kernel) (by decide)⟩

private def s66468 : PLift (exactAt 66468 = (6628,207960743)) :=
  ⟨wheelJump (n:=66086) 382 100329132012707253073142966794169520470886448231325380876865629436870549428863309291523718460561241884809283051242583480403307596106951811969425901122269516702077821916731064372617286713229623763220841762304 4400053586355773093843416553595484184026968990429225659696470372388659398677558330649817564141635073203708592724035101139172443509424572942540841 1564018587142069349985349405213709253679708381564665560038974896638907042551821536882062253045457380431440953945574763360830260481682732204553114 s66086.down (by decide) (by decide +kernel) (by decide)⟩

private def s66850 : PLift (exactAt 66850 = (6660,210093693)) :=
  ⟨wheelJump (n:=66468) 382 6421926998080323639892379181034498531621075402183049551944163327195591270246668930107946701777731366497762499955549183050809246584884036029102456346798370063767761635414681578896813971468774270780398625162502 23044383271715309341472403437574232651614746164833000170811092529876197174457858065679758952410657808556426482269737875104389143180445673309178276305597339 3216808427772056534192901039090116132609293020524858944375988705174265213026526992199175027202260818988496485125481999749803689447998574654221374785144140 s66468.down (by decide) (by decide +kernel) (by decide)⟩

private def s67232 : PLift (exactAt 67232 = (6700,212775609)) :=
  ⟨wheelJump (n:=66850) 382 14156440271539257434271558820354073821552781379248312366611300090476481269410104722095917006113866061114483702828525111880388078726811664648149422517680829668075478511868480645500322523809796656500050254757888 11360041604604609431790136419028741065643255147826314625070036399467729433712158494867790584002368931699606229257870264304095397606782529580976825673943102160169331529275933958356623828529338401 6908173909034211290320977933913836924730777755832387913336696668174240047072299578685707126712022924824475682764855005906612802549159821312976467997236296733155466943852719022975989238652096245 s66850.down (by decide) (by decide +kernel) (by decide)⟩

private def s67614 : PLift (exactAt 67614 = (6737,215271044)) :=
  ⟨wheelJump (n:=67232) 382 10274349588747221181569657893272704575970197737152854176604574437984073553491376546584695847279594008285772005731697386510481559257289454620498468481275305722949586281487070497761031960575111320632723075565859 46873640438932077123564546768857536871897645560376715197010840768210659919317236859998666333162713308022083951617970063234240750987843645533261463329343548549920786166314350707291 13451468505761520352891592956345927942961188156463449377511801404577030977357984155692362221648386091303244858297559326715342280523657737479818077972322072209726128213375172078566 s67232.down (by decide) (by decide +kernel) (by decide)⟩

private def s67996 : PLift (exactAt 67996 = (6774,217780619)) :=
  ⟨wheelJump (n:=67614) 382 5970572456915744753613624557043520152205955279497290702189912297089071709572491155827675991879279433694144357809147122482058508273106758236267363064185209453800432132101256001383939731957969837010979072 57772732322830294795250372962471505859256620960300002773989627405680547166877594867687707361915408919189468138243770763544250339131373212901047692778332338340419173096772531963519 49036347669959270640160681844338360616714911605304874232341449255422470911182921221955777441796741862269400963765334777801145075720309402845604083271687312834008354565395770952421 s67614.down (by decide) (by decide +kernel) (by decide)⟩

private def s68210 : PLift (exactAt 68210 = (6789,218802312)) :=
  ⟨wheelJump (n:=67996) 214 18483539806759201164984683627451070698176853046088449486214991407443789678897392803763352447381952587875067724438064 3150903707704804744205398060439823479786189761846483600782485251102096799 1270757949204907920784130596097973960922349167659308172138858153113071928 s67996.down (by decide) (by decide +kernel) (by decide)⟩

private def s68378 : PLift (exactAt 68378 = (6800,219553393)) :=
  ⟨wheelJump (n:=68210) 168 6365870271446638997796440548531347739882272653883946973614089959731718176001029853491494912 150395074123510304525985304477899096236348603652151451 35362628882374072600325674367173248233693142939197376 s68210.down (by decide) (by decide +kernel) (by decide)⟩

private def s68760 : PLift (exactAt 68760 = (6834,221884919)) :=
  ⟨wheelJump (n:=68378) 382 4728471776770723092687489785013136205642503824947549753653474747700973171609965515982730084457691534561842849109528459009270897296480180213331439762009598969668713810935602008163080527079358275455414991518172425 268823384057635507779153236563438628126451255656090498177452298909071254009312189350574157475171743205288451366800599247122218747956842570037980384860457453589400889 180735236698575402900581433998774513286750260743515699515253027101408770557983717752202786231453587882993402138291298112630427682904560117253267717346616339307761136 s68378.down (by decide) (by decide +kernel) (by decide)⟩

private def s68814 : PLift (exactAt 68814 = (6839,222228838)) :=
  ⟨wheelJump (n:=68760) 54 7448152791461204266582016 1539681036689192897991287 330769812158995910107996 s68760.down (by decide) (by decide +kernel) (by decide)⟩

private def s69142 : PLift (exactAt 69142 = (6865,224021994)) :=
  ⟨wheelJump (n:=68814) 328 380921465904219494743414858409259019734991292198764335367895584087953165315250915804394419536160190026158111505356362182521711893697443484563040047464964348282186966429762683469824 637901014994431226413921085951930040748964657537973881468709755323890796212697932094979337347488880738198657977723709495225767 546823681285297140164807714987469281135365241408015015672879091055406213112477177883507317412733525129774872473832805364558072 s68814.down (by decide) (by decide +kernel) (by decide)⟩

private def s69524 : PLift (exactAt 69524 = (6902,226587355)) :=
  ⟨wheelJump (n:=69142) 382 23161097663116983253813002439711780585704628582667979705007636618806451519007606630578267568125570989148512021419051115594690896576049955614130661648706907002562526470099640910819205340050513873099698361860096 130318874989501069740985624235424635837893664333876622930439845231241482462336299627840222976013888281560999607565543001149630591555802400328871025826002219081169479728734397390693 99924137398874891343459534517735327715322052622132513616486293054548121554899927114109110144410138067923141107953242540699617899042911498564515063448312155225737419275440302266265 s69142.down (by decide) (by decide +kernel) (by decide)⟩

private def s69906 : PLift (exactAt 69906 = (6928,228400759)) :=
  ⟨wheelJump (n:=69524) 382 7705631682066181089737471020629841710655887652325239220525588716774489455522437100649856986533112251631452539888753379138056575156851365270377682294921690299126139377814153291948298868931236609186805840808829 854162399079401715277225218149638286350216305554999534540545383033996798650677914174968563368467350510828214852518701366162151 394181885333789093324245898710880063406338493263488361700465420309044401518469910892671515263371495805711872118805911448228115 s69524.down (by decide) (by decide +kernel) (by decide)⟩

private def s70288 : PLift (exactAt 70288 = (6965,230994516)) :=
  ⟨wheelJump (n:=69906) 382 42404400817180602394335194940534286479670104249243397269166569547002880334060969613701401300790723819649524959308368289481046982157194334760059665891114211578117683355993748314532024296332460072890851484434458 195840546520162481164404453395117308499833680192427695326345526831872161322355508330394371073459785264439411279323927642585677186323866417381467812617872879100816396849818597992921 44379304275137703403392565848917639026713137018394769803840350179821845608103191777473352690117122863826884647658595469510427747609356231511928688926737744782954341522535569252764 s69906.down (by decide) (by decide +kernel) (by decide)⟩

private def s70670 : PLift (exactAt 70670 = (7002,233602403)) :=
  ⟨wheelJump (n:=70288) 382 673297440547454555853292205280077421457899763929222309704001219708694339281995409552152103780179363161869662175581623551345110918101502345675496825331457459155370083022326998541195971733308189446112721965259163136 239441324617581808959490460210688089975270801625494473911584115980416513007466868858799990271370865165554212204035987613976487060637366402875257629004945213580643971686641321802483 206579694836681552157612980137885045210100118531842061445161475266828770997259460153593830323169387219600959390641934113109695357374732012434704789770721156335854687167423486407040 s70288.down (by decide) (by decide +kernel) (by decide)⟩

private def s71052 : PLift (exactAt 71052 = (7036,236012503)) :=
  ⟨wheelJump (n:=70670) 382 145171411343344078148610842904793078158504319948594098686216166528295828036699196689513970731100168892682840997481159901214212680055823270241002627317650129285170888708207276909305769686622189135915637480097294 829650123744074094610183035447198459924306642829781999601717799841045244866956628759666580523253581804409954099073483543327633361259992708953284039804912804473114567 389349950923493852723221687139045946978044693660539268150438342534683102057487945303013720320605887773166696261814030153593992191635819056656311012623835943966305175 s70670.down (by decide) (by decide +kernel) (by decide)⟩

private def s71318 : PLift (exactAt 71318 = (7059,237649788)) :=
  ⟨wheelJump (n:=71052) 266 677310596352636702906317019510803126733537169360500627013843554830407095330376537045506545826333924470954120835000756950902768400993326006292 4028216273888604766849968727166490902361728539919443513204772866190015319558502419686556000575977772933277816983 2016696370675790440200276970691191520853224182345969158519805032432533046372131633526450170264797484808829952013 s71052.down (by decide) (by decide +kernel) (by decide)⟩

private def s71434 : PLift (exactAt 71434 = (7075,238791726)) :=
  ⟨wheelJump (n:=71318) 116 12341315566183970048543986339506214942465074844240122332160458788 453273038952561461328768903340431702960852300953653762891604090250954251886667 396403338224217187623485863187534768412336001185263927091408067315544398078496 s71318.down (by decide) (by decide +kernel) (by decide)⟩

private def s71816 : PLift (exactAt 71816 = (7107,241083494)) :=
  ⟨wheelJump (n:=71434) 382 568960873866435117115471250521223401339845349138919783203709306496583529158202711114107548784395506345900290257728532980875696145766374123303838910873545373487272247300146404660264155536084858480556532480 229426347357669521426017721386527315093140359973344699296751514486678896145968648080100679399882509519698522737233122204552223105797185420930129916977080193 129884577483614689473790964456557808702636292648778006303681915348655127786425993477452596775113298710517549184001597122966733015745407879896013621169170464 s71434.down (by decide) (by decide +kernel) (by decide)⟩

private def s72198 : PLift (exactAt 72198 = (7145,243819306)) :=
  ⟨wheelJump (n:=71816) 382 14151777236689121382758621923600281515272345413863133762805397036788832724213949255664515720598007677380310387418106263367144697223107824863632393748029462920530799856443728239649226147004759430329990957629445 37799245737387167046409179873574540194425486705243712839318245640252618756548557985778330578214090669098302001852840044522005327112405157355373526947442798099343800185529089648462948643 26305170431328491214858675960740982946096387306994045954074050624328155903640433372668006491171592792949703582730573902618500333443452486477334373136677545650086294560690900809663314336 s71816.down (by decide) (by decide +kernel) (by decide)⟩

private def s72580 : PLift (exactAt 72580 = (7178,246207795)) :=
  ⟨wheelJump (n:=72198) 382 76696922500733212235264027963812973895423093733745662094734754378335512963531479595219236796202453676037707400856644698974834895585537840960713835898010215737842612497738728636526063843610417076855567889160 23285666090717750863345400077421987956032037612433324279040165883066228054452661637428342176806955668286937601984539324529915580333645967694407898142529226514401 15372828759255449699083463757259818543466371688115439255258874007762325977295386046078051845914766358128087811602773763380152294704216901957876165555272514345641 s72198.down (by decide) (by decide +kernel) (by decide)⟩

private def s72962 : PLift (exactAt 72962 = (7215,248900888)) :=
  ⟨wheelJump (n:=72580) 382 117955925243664854888264799746307886394484806235729743086949225968541792589963551141733908334700465670575323370094440067858735357109518304423629215050837195404244810921915483811954959038700338741369966170 786713564130692071532628851861550455742167923917974415390883628071518103233886448149324656788649416835881204078982036951287067302650384920092964486738069140194546547779340677646689 518168909621299509755394517370635399580610250881197286525453442485168234202266779654093584885473386858055428296606048004570418834559522311366906836787954582265338138019637685688008 s72580.down (by decide) (by decide +kernel) (by decide)⟩

private def s73310 : PLift (exactAt 73310 = (7241,250802100)) :=
  ⟨wheelJump (n:=72962) 348 417715599671277571616633299710822549422895620072758382236686734394681076245475180959843834483405740174365683388225925514135022332604419360271057958909955376184323951038066723970686782543169 2920619609805059027260645537102000731419996815457642687927901778705817895458574985192140202981969387596434959499918845104838087 904266787962460557362835060849670213428680860577945709983883840349199400224376361815150952495027063868087036961340962522713801 s72962.down (by decide) (by decide +kernel) (by decide)⟩

private def s73344 : PLift (exactAt 73344 = (7243,250948758)) :=
  ⟨wheelJump (n:=73310) 34 2523429763281342035 5377142237 3886142887 s73310.down (by decide) (by decide +kernel) (by decide)⟩

private def s73726 : PLift (exactAt 73726 = (7280,253669767)) :=
  ⟨wheelJump (n:=73344) 382 30099121785964733704172603213766247098287417959644574009917256351539931029882295994278638174928044650251163668376326994795986448233189320705501398451349270587489133823118999163811129350702564826917551603732 1152196619358719272350879396353921116903309511109875766009886404035156073737046052992549742515052405256365940967865598583921526267348646450216280535086056599729064321439402630274453 981613397488753739282931413798696955706771435320860058369342062385220178552126777490544953716345043291118274610833421567593255466850296006817500877048787334643467100877981189390273 s73344.down (by decide) (by decide +kernel) (by decide)⟩

private def s74108 : PLift (exactAt 74108 = (7311,255961554)) :=
  ⟨wheelJump (n:=73726) 382 1643792470843119679805486293151365046520033047218271108568392941846619414161047579031347505747573345012900639338092724552593947449741743856620735831412929028713287414054203547742627369084833773007028723466438656 8573808338189448711117239605652011612682540088443994073508799740188581173832684525666870141380300010232088897306912673704186192551307572720325938069637 6784773141863153024371595776944859570150014469988071038503748312005523012878836115964272964138869313533578884279712394785521164477881483568800458054435 s73726.down (by decide) (by decide +kernel) (by decide)⟩

private def s74490 : PLift (exactAt 74490 = (7347,258636214)) :=
  ⟨wheelJump (n:=74108) 382 527414236561128071562142830009908227200619071922744524139910464536200716687812990204247691297617048878944422457749846803352251737799031490218670026459372755686307828189806724834495488299543028536509892658706 22634075250437481905120017464606892812554792124209802575575831314704446623640469683468848036481206996838529439760929863032931434555045677707943881007401531472291365062948590649 14421833926329515942536067281405449009386999284072665880044730723466844614933081034234993580587653886198028451421005043807469895921512783932603181932717806632374217253598351211 s74108.down (by decide) (by decide +kernel) (by decide)⟩

private def s74872 : PLift (exactAt 74872 = (7383,261324966)) :=
  ⟨wheelJump (n:=74490) 382 7810622790432333912593054842326155350908380424454584991054838621876288495398757558454617203171547332931342398866023905965926264122679520191166675088643102628508700943942871621997450511425714699956863726062417 27347576813794590025079664461116865873253323187323329546484710833636865185160800409557452242533972477677427699555161988780547180629966046746314872850916222394879547349807526373 22875059214009891949040308081526355240286436456236433252322559666665357198261573934767417702209999568733833909071445604509173552583194669600835000424082070796107673414166279236 s74490.down (by decide) (by decide +kernel) (by decide)⟩

private def s75254 : PLift (exactAt 75254 = (7416,263802253)) :=
  ⟨wheelJump (n:=74872) 382 6537089488563445729112632699431325126829939659759019843673850155902097700077872282336730427078712882987677001051392170945345816624550622398763482392775896254989811019010452167719293642051545647993648444355328 77667496042742793775074919632462034345647858909024436585438586069997273065587973734987595210080417341867411405703469720875854036343671752883386812149150681456943 65079713719104099488085386336064704964496278753052363001388068079343906001825484355210959899996018437646983446272469271175459242400549789845552295446106439608387 s74872.down (by decide) (by decide +kernel) (by decide)⟩

private def s75636 : PLift (exactAt 75636 = (7451,266443158)) :=
  ⟨wheelJump (n:=75254) 382 130429629799317913217934384094414150835727815674563346161553565496189152058135397682682071493662361147831077257117553151144528974687331939252930832774628673233008652517673141287963208245662761378098758820872 523539564845329700796147931114475816309330893017561466835709364043877296819607803532682814697057306806626498053306912188748025654007216749341517087889644645656598893946247 68821097313722502066128344532201265628003121365706819366478728663551336955660620519702996299898368901322785088892678009493223476045533881516796142553302864867694573817846 s75254.down (by decide) (by decide +kernel) (by decide)⟩

private def s76018 : PLift (exactAt 76018 = (7486,269097065)) :=
  ⟨wheelJump (n:=75636) 382 18019111784326322210322447141000379286674506156870412168042640017077965572399768375436497473006873263143897431775771100389400181833312108157422741414965874581525237615681869072211051941682959390185405481549845 621726184202478487044894838031637364408925980371942953444349087403818347336527684592351869387407341924973386075684629271532742199567210761964607727102099842066827024644057 219351273347224676453166381438623151324350590223193997828163554493376620615991391080769242341435180047126790163971460024186935354306080843590788879509318638130774511229441 s75636.down (by decide) (by decide +kernel) (by decide)⟩

private def s76400 : PLift (exactAt 76400 = (7516,271383435)) :=
  ⟨wheelJump (n:=76018) 382 3113127631027895768302358363357309163722592203492141412069762744603359040692374419216940441034858855529662239665249435934034520456237831127604788325556821918158353350744292323766417854911919147547621725558539529 288898549448852538329637892010854377512002381950369129572347153282210551609980384647987919732057491015165900475085227785317740408567671681532261933 436103929089848867638330922109253807689409655389156188456507644828873691703361723746553606632022494795909781074976346284305755795636187958875623 s76018.down (by decide) (by decide +kernel) (by decide)⟩

private def s76782 : PLift (exactAt 76782 = (7550,273987559)) :=
  ⟨wheelJump (n:=76400) 382 1080301843543863904584516653234688024057304551325879276923593575941691292469810922187769074003132910029721828357614619509742460536187569214406045599332407129820982979779763464985647449968354536677783040 11539766288732999530559292758816648898480618958086782273298095891074346670760616619612313177716222268950356108653252308113145786835265557847069256976489374594040186027 6610931922581789786410596849968449137347343983013930314523282580857263899714886466147222022442776469915222679368921702123306982752964886640394846203155558712566697465 s76400.down (by decide) (by decide +kernel) (by decide)⟩

private def s77164 : PLift (exactAt 77164 = (7580,276296631)) :=
  ⟨wheelJump (n:=76782) 382 11559660184484788402112561242361666336104670951402500498034646485718256123005962582897987390866453202021361358760907707573211460541506698342036325941275090774242474099313451121653222370595303437509169043998735 388574783562660069276094846396313282876356623283460438829399109252257096989504625160340452796688067138495008445561309995608421858176451991433481227 372496879708408253528522777708661683103246788889191099909435126496442517088814233421186562329714833569915972910616920226244170385066593094319304724 s76782.down (by decide) (by decide +kernel) (by decide)⟩

private def s77238 : PLift (exactAt 77238 = (7586,276759811)) :=
  ⟨wheelJump (n:=77164) 74 8048365792986035819910179440966107136 211636787754948802130106063547 68363367056890341698972411478 s77164.down (by decide) (by decide +kernel) (by decide)⟩

private def s77546 : PLift (exactAt 77546 = (7618,279236071)) :=
  ⟨wheelJump (n:=77238) 308 118573147023371203624266070672018364762971709850456414145156617428038708086292990076942861196805936765494394879780290129872469578176252327286852552480462904919985225728 2733187954264931721404207086531316393612333584253922113989103711658222788535861878714478603960719108463429825718636669268529746281944783635349794380579513981 2500636674043374510505501754910354454536067335008362161156229271021987609488014210784564282069376514375062029235062195070507441837990790095284237455521080465 s77238.down (by decide) (by decide +kernel) (by decide)⟩

private def s77928 : PLift (exactAt 77928 = (7655,282111188)) :=
  ⟨wheelJump (n:=77546) 382 95102629785476085594573678019357978060584781138834029619061741384772299204616730535172927730094125543425308956779790730860851964030624719458686493269233744391770654311364302297795633094850089576556152620056576 8846596854529644838844696648131119795508397587196792001876906002988041537109206711758712335240338792456885524208535823036082919270212926725927913004006420951113600519264175294134081 2600025381302088362647585144900400004598288052634224520577592286010866435893771826002759424624452216034264950045969506042482697048290297824349901033920266485888403334252108305875691 s77546.down (by decide) (by decide +kernel) (by decide)⟩

private def s78310 : PLift (exactAt 78310 = (7689,284767266)) :=
  ⟨wheelJump (n:=77928) 382 119804672956067138039852886807879197057923801462000512143601893296308140677602035554098944199790339589240423533505663131843710052438565249781867085945655152127092009129659157534596889313197539372738347008 22588608507954402854804922954284761807685019047859475660615683385983262753235561711449236819713994251864344449056459536480779817269917052332446595963340090476096516381 5661696349389924396545010920592935308869346466885729036081570289537944496652526777563317062848878219700917633149260028427674160346026621117953717090600205742966570767 s77928.down (by decide) (by decide +kernel) (by decide)⟩

private def s78692 : PLift (exactAt 78692 = (7719,287122512)) :=
  ⟨wheelJump (n:=78310) 382 7730536935995617924899227734479559907863345092362094522380112984084580671876631004258167747077216646584574019534247813474774732524883982604637134581317610420759226630432653633132615072409754717969344958046976 703783616137812299963982699672262939857300858217708029275453922473964240302947493512507633232066610202873512359534593692205032012093384154749563177 402737864140732766296202134456593085408521592979463924582284694296929909794684946736848066719531418175432187115808796590253938944445311294105452400 s78310.down (by decide) (by decide +kernel) (by decide)⟩

private def s79074 : PLift (exactAt 79074 = (7750,289567363)) :=
  ⟨wheelJump (n:=78692) 382 17447356143714118290653479947867650319403910813134782078175990701011189211368263845854779218032040696487935172804049317474767426937993509111268008000656960979926669980876870227275860497955928153321482661451032832 63620918696893416051611120792525215765961490337461736645086502605956229402686277367490279906479608886225621454490652019518806272807619584390795414585041 7078180829227048878526528935004417604814361790971818484032201053128105209525448223406529766777197269515952202300771292661650355532573839252544756151403 s78692.down (by decide) (by decide +kernel) (by decide)⟩

private def s79140 : PLift (exactAt 79140 = (7755,289962936)) :=
  ⟨wheelJump (n:=79074) 66 8086528972670486807599972367 3099439184643734883053777 2719907011336335086419665 s79074.down (by decide) (by decide +kernel) (by decide)⟩

private def s79456 : PLift (exactAt 79456 = (7787,292500488)) :=
  ⟨wheelJump (n:=79140) 316 1236750248843168675464092582810123104547944346981718910574253312625412808001219113552320654674220973360525427479926685093866078595446462928444512031201535300679419219056525326 5976808580005216417852917864963133445086572909607878302732548639242683379929724790188782536206892369153364740987863660940726636846120980028292365822704869377 1502655571081279018803609197088442228890508952589816036519437146930047567872292732022093138371040770148837885588709124552441316552707098871406820281903108211 s79140.down (by decide) (by decide +kernel) (by decide)⟩

private def s79838 : PLift (exactAt 79838 = (7819,295049692)) :=
  ⟨wheelJump (n:=79456) 382 18219770047421883931413817164561419162840432133894771941608423150092374699422275544280615509270361630020764436323060249139166082973325242917141772946111340427659941419381618474279264955133206800013920628535898 6920479246873247625162238116479628647456134475996266317326523420882527686024481971718682597025620056098125805832667066814571292935174017480959199655206629881 4615994110853149642351041250649051616874480436492155538546045952527364297972057909114176224103812431201181639939748596119709461365167906222214103485474887638 s79456.down (by decide) (by decide +kernel) (by decide)⟩

private def s80220 : PLift (exactAt 80220 = (7854,297850399)) :=
  ⟨wheelJump (n:=79838) 382 61642222879380599939641961368961820518371027415232271133491575712258283282735422912396215444598077937373067261558170994066446688352371554042891660594167699849483946336001105273514841986732341751630051988733952 4092325509188910115046076810085656288995720584622067774841415905394678344847141308473757075425464826356446709542167911476706412343185090089262270316723085742487371290791793 3520605184322404011362825043279816966955393869921959735448637349736707545549564571992337453700960464207175322405700343014351513749530112319516897275766789832424878575779501 s79838.down (by decide) (by decide +kernel) (by decide)⟩

private def s80602 : PLift (exactAt 80602 = (7885,300342394)) :=
  ⟨wheelJump (n:=80220) 382 25886167664906199464862164134872828399862567904047169152220423986615287340979555764169208814975650150115002238593226375171068915694161289991469004450213002917082615206401529940618136715071784508578276048896 115010211301271235117541441527598629613909697775291884853533408489729489861520530886857779571692866684654926162572820934670840754683214274558811170598549 79762952972521115568447979481450171201975903795044334356308758191338158097147907267048235398439159692995762443400206995108400353527219046520556675822990 s80220.down (by decide) (by decide +kernel) (by decide)⟩

private def s80984 : PLift (exactAt 80984 = (7924,303492539)) :=
  ⟨wheelJump (n:=80602) 382 29567092651006019038585192915512429419916353518538939383463059409099261120201330768553225372546885718912701797702743906479778982414786639127668296258451359692966653616580454346714797651417168798355020771772928 241744408365782372450742981605061928955571883436367368413633024402578621571350133857225996037912151936116906501341907687747216088770241821808387601903275759681253573540854431028717779472093819 214338984004902154516720230523094398188911269264351402899919341516570176009627413672112577458096414434791027949067079532464852386034119493469791988372579196811283753640410873935144856813584880 s80602.down (by decide) (by decide +kernel) (by decide)⟩

private def s81084 : PLift (exactAt 81084 = (7938,304627043)) :=
  ⟨wheelJump (n:=80984) 100 4214374430532066574263520931741632862857676563075629110 526613029962760867685232541613385884289242075807632709530156262780447 200660099637664739055358832289747047840849074982967120961974989240437 s80984.down (by decide) (by decide +kernel) (by decide)⟩

private def s81366 : PLift (exactAt 81366 = (7962,306576657)) :=
  ⟨wheelJump (n:=81084) 282 300876579314839107719398847784168143996814863280378074030589404734364399746316786319161613639410243720547584907805390091271182105544377772353 6818550419466604707121514679740754421984061649427782085429654201246303745517601007982791875754262962634048262353751943 4101892940763815988290346303165338695029030195427678122997144388885096813348488120462036044573262520501650178404418479 s81084.down (by decide) (by decide +kernel) (by decide)⟩

private def s81748 : PLift (exactAt 81748 = (7995,309268490)) :=
  ⟨wheelJump (n:=81366) 382 6904018784583092796020797209606220800717793009758913229123046667852176327869687909657096563638922983767586624018192920525335434717058116734075506354032387516357294620754857711221742756956105290591777577385328645 1203968722317793571042573443304790154825655879809921280951558011162473066927724881830314934775777991527254556589361849346763069057218022818853695194183897808482273 1051464416281714949033559331389015018765217779345817269615702682232400975702045616966464230829827887877264940192375528917290369460878557358176492343397903255694805 s81366.down (by decide) (by decide +kernel) (by decide)⟩

private def s82130 : PLift (exactAt 82130 = (8029,312054252)) :=
  ⟨wheelJump (n:=81748) 382 10374155613515145089875304924497104027625788077963284504306394888821409485509398606203332289002186052278654401102502101936592945797735276677772496357722811654126945001299302786606358835435993680153595160694272 114235820608553786548193407601596306799855587829823098057686885624400946178559642226637175562877588502087376934990863993365473020474903103915497082536476723682552092201 107462857641201167780711402364198063402841676999092047217679695781750216530370403154791688027767017583884938186423625992834062625689709899940817398724854411426059541957 s81748.down (by decide) (by decide +kernel) (by decide)⟩

private def s82512 : PLift (exactAt 82512 = (8066,315099877)) :=
  ⟨wheelJump (n:=82130) 382 6421221097216572840202196746132938652137211063437170626376563482340259540719427199659167143165094336205948534860775190502299415084369760465488467777792765389990152798247477692219987400427167128965157864079371 74567098511719547764300892505499493760423190188104846166673002078220365391724530744068751477604318061004991122099718708176822334469928976358053572293344797034132732382007225354988773 63601125959186076284419502177537109716836812584121486355680587231414862566104131035821292773999104696655065478477930189335369760563623518480879776690113804835986509784824732114331876 s82130.down (by decide) (by decide +kernel) (by decide)⟩

private def s82894 : PLift (exactAt 82894 = (8100,317911727)) :=
  ⟨wheelJump (n:=82512) 382 2552644016832296045545979300057275963752583628058216391466842739715488284907048694954832649348935639687701934064023834197693390099059281834175120122730352143993867660942825855373904370094863128421009718 156832634469817916068402786218439936401711468639458139043313591640596322689577853212552676142179609373223434448480570645656067013346021611728460614421159482772950050581 107248070856539062544386559335829332759317686294965432713793297222957250024837245783986055789406482596059926001690016711800336682957204250167399722709752994855441853603 s82512.down (by decide) (by decide +kernel) (by decide)⟩

private def s83276 : PLift (exactAt 83276 = (8132,320571339)) :=
  ⟨wheelJump (n:=82894) 382 514765482221651377849642171317237545121806786379558096738172338021715957272644487051466174234596703524247012927424960071185400378737286430782508879512126855440996309231572777296343436830719694634335141897 26876510973035689220967641037070995551128611877981613150617807712620217010108335186311682551943987661353042386970077480963084736244651523261326741560766098773 5302747138751725963129401359471604375345185281653055173118116201537540115765813700487370567644226723234086222518065292851480063249526369623098202034633278352 s82894.down (by decide) (by decide +kernel) (by decide)⟩

private def s83658 : PLift (exactAt 83658 = (8165,323326234)) :=
  ⟨wheelJump (n:=83276) 382 57454103473776871541470074985785508524699870996809009811849093878998443144241857921343884763976703477762907689673478043874054078803706933751590490025736582806113941041743989011053828198912350783920646001157 2585207563195972766641311234025474475966601343146276856373905865452661065681129887830424813086446816025465511166830511325071615886501069740212652793847269632800883 1466686748910598140217852662976068497963518031271408252990273948881706588605432332375352793268329148855329788256849031050256041330599103353930359611404107678024266 s83276.down (by decide) (by decide +kernel) (by decide)⟩

private def s84040 : PLift (exactAt 84040 = (8192,325590115)) :=
  ⟨wheelJump (n:=83658) 382 11598148186463694252816937409878377810379298862535991952454252192678738637118642750931123452579731883401461418094188098903774845034306193915926843347754062856393401717882050569588115489043569525994065463541894 8594418859467662990950114128305781814711569137081255471417047931332460011772866018743414251270060774802398130494377256738548018089443 3358243010283496951777585667432926762801071683841840585985826235403334022432082666299405088253096558996299056701067649043295629255151 s83658.down (by decide) (by decide +kernel) (by decide)⟩

private def s84422 : PLift (exactAt 84422 = (8228,328622333)) :=
  ⟨wheelJump (n:=84040) 382 18009079254052378344901242379819076353773880755023630271961681116111536115395894442113644350413291271138958781121244547244887730777771345454623320964167705523262935189698704781026586443970034919087787166691855 2072387674015107201655441285449330040494085612726952494172909887863469862475186441123008776048949154378933374568214326133664728351660460863114004288694794622394098856071746448791 167526436842564263725749579466565897229940656342394128833593341536128214545914973662239977221153630901496383974483866631446799489347368523134921693520851923131938966766034586169 s84040.down (by decide) (by decide +kernel) (by decide)⟩

private def s84804 : PLift (exactAt 84804 = (8262,331498723)) :=
  ⟨wheelJump (n:=84422) 382 87351733570485386296482067774047725889542458137915951537300210068436876882143991010137776567645458842095456858539444834937197351499078869422090838999367338238502679139153158416682089962210095863055270448990976 339255860458070528576078743615541236434688680086926202104442232204968103269361846462910914599803809643579108309764102746957754212178721227177079833100074700369579597973 288806071294315556759901387021630341751098109785040677516888234800816800127883255380578641426474801740222167543282257731605801975793386314944361709491097263715212268986 s84422.down (by decide) (by decide +kernel) (by decide)⟩

private def s85186 : PLift (exactAt 85186 = (8293,334133608)) :=
  ⟨wheelJump (n:=84804) 382 256017633780390899732818576294571307580139738574501286940592150734868628164641583707506099400755691938318153012714330126177922386497200916496549306781517071207192877694248018570963313743853023400030095802368 647722448897589283871098068749744368628984107853313786799264969288426983860395480552236313313759207098355979059201089067634489969374321702862550471384843 166567043867948287369092424130158653345683648683638524152262217039260257877068292354161696311432892026297992241769988271941774148296790390461771360963055 s84804.down (by decide) (by decide +kernel) (by decide)⟩

private def s85568 : PLift (exactAt 85568 = (8326,336950549)) :=
  ⟨wheelJump (n:=85186) 382 6617579005264148629716477932403522409285133160515596512755997562293047260361908929816693397815774963745704084880992406554384067662264241896548971750781331892914265125122828028292435968199787693427057086462690824 5391300574990364473885534529397121881078463759576859776511628020988746231585905189981916368890289006636253482186174561638028705379113760715019303280582094654782341 2820019389717019612922579769912533181303209265970221742358460826519928440199822493994558746723414714896534288396765453213029302871434494352814124059724608572334106 s85186.down (by decide) (by decide +kernel) (by decide)⟩

private def s85950 : PLift (exactAt 85950 = (8360,339865769)) :=
  ⟨wheelJump (n:=85568) 382 9869221027848928376110588528462682225734412439677586352932729750644639499844225122653127902227755241283790442704472726073393293198791871349714485397833277584203888639117621740840429601320936233853021936571918592 535216740682226092926822773745541317033256327277974237998883293420991009747974524368149424691315080815888076552810621123627827023493663490989428089326497104799196512803 5040334309365158188545968106324777222818459035192718995677746459806726073096453591289097578960979005631610643017463657450454959443333807281964006267616531861369599305 s85568.down (by decide) (by decide +kernel) (by decide)⟩

private def s86162 : PLift (exactAt 86162 = (8376,341242985)) :=
  ⟨wheelJump (n:=85950) 212 2185182657980430560746088637067096537991368402619445666404302611634089206054539701876970250933914303146328428975371 9080542896160449080076112495332515508640422956923630093674797521259735236463441 7880634765381522894617129143480912433811081411580509193648886544884781939809227 s85950.down (by decide) (by decide +kernel) (by decide)⟩

private def s86332 : PLift (exactAt 86332 = (8394,342795447)) :=
  ⟨wheelJump (n:=86162) 170 8318228588784971690875498556545309139263945094680832426409756679905533780749811597932232803 69738302321993377036180780214006430835181129608658741991641731914289340885563381567819817 40139200629738816344534271998036947051683213020268064813741730025363146567455332137912338 s86162.down (by decide) (by decide +kernel) (by decide)⟩

private def s86714 : PLift (exactAt 86714 = (8427,345649922)) :=
  ⟨wheelJump (n:=86332) 382 1643870427154160606586978554827659880650337210856691914509787734657604818516906754772710684026119263487223462018369212738774594095490715491514865886053307010315082331474413863346409478338357814311810667607229702 8344386504964002955313927166828224748205986286129613081016671240596281913719745259657659527038484777904695723032011924445217583525389023010750484101691254667927307 2781488508332154287440501092830925943846668490730215610773326493297390643763989857847758449923187320851061801691400064571240095197307801309650738554619891971482481 s86332.down (by decide) (by decide +kernel) (by decide)⟩

private def s87096 : PLift (exactAt 87096 = (8457,348256994)) :=
  ⟨wheelJump (n:=86714) 382 40837095773213825641430298505147939632379942085378880226272364972207576666359868446160401965157950074183650615189076522866442274010104951367213160502292001017484009284727364001136559601394351191056592142344 14823231189699314194928093962085249449795533860816669967416881769260475602858882875444694525930902148713317802525401853848256928755418185885140010151 7208440263998958050590314288784616235433019542230292621907389297771954680180976107774285661933511921841003123900728045245737500740598129498351413594 s86714.down (by decide) (by decide +kernel) (by decide)⟩

private def s87478 : PLift (exactAt 87478 = (8490,351137029)) :=
  ⟨wheelJump (n:=87096) 382 14243170487178496959458457995864280510397183562369981434892946960838824651463022375920178302098554098803519832043465631218090143198445588727221550346443188373302702836172609875328114143326248736991400366702717 11198375455807215144657140452218605400418678020704759065360480477392198340997177620794111622763049369580578445661858689182739477192994051959787673971350712538609179 920945042167668590627706389572731128532813843869662836676932927740468333291178656508078936238149412479127576004471854328342130833393046765394009898571725286026710 s87096.down (by decide) (by decide +kernel) (by decide)⟩

private def s87860 : PLift (exactAt 87860 = (8530,354642997)) :=
  ⟨wheelJump (n:=87478) 382 16766829702449158197323497911623348401566770277683668657469445715916939114014832279371107299948083075845096715039457145770156226618724560710697107341326825874905931768478617302311410848561538243190012632581024768 512750571716610683448057691870347106815566364786802464851671478579360357668284469808974902217047450845516558350360674860456683146457202578796075493612661501930568139028055288511657137385589126502717 6537883683920137016348896315944296486203595759146511703008003730193936771853628638135109152774107769448015588725077552888013838338849378596987499395965592092672277412814370145409242950819186728392 s87478.down (by decide) (by decide +kernel) (by decide)⟩

private def s88212 : PLift (exactAt 88212 = (8556,356931185)) :=
  ⟨wheelJump (n:=87860) 352 26153292945702801342644548752896869185746894808139524037430659488833429048583360585903036046648373452951951634352104268096906567549637028630681519685962142253099211162677490529124474683412 360969479329295088420301618509792498767521890593136028445491749415712946803609814472300892961771759617206389241170329472881445319 112781485366824920889483134717676928451933060884556420113505178865407785909606507381526292506724141422219295682447903918648033660 s87860.down (by decide) (by decide +kernel) (by decide)⟩

private def s88242 : PLift (exactAt 88242 = (8559,357195886)) :=
  ⟨wheelJump (n:=88212) 30 5673653307656 686914963305091 628968606044967 s88212.down (by decide) (by decide +kernel) (by decide)⟩

private def s88624 : PLift (exactAt 88624 = (8584,359406731)) :=
  ⟨wheelJump (n:=88242) 382 7760458258543908857447641532887079093859092149209973804634995535237845120778539186791148373028983366762274595702991982736052319888074537895536311381082562546935268895356211949996743812472974765127617460111399 4628593108950425285794418790009413797971859015370081686809564203628039196937029614670585755138688902717217266773981072190977 714310862632321239595229636954393929076719863118766537107733173873391924275118647333307069622450771056266156391420416116510 s88242.down (by decide) (by decide +kernel) (by decide)⟩

private def s89006 : PLift (exactAt 89006 = (8620,362604061)) :=
  ⟨wheelJump (n:=88624) 382 150493698650862514174011141421629058043801475820591154122280734871132605231276752414852283809938638848589209181396797565028661626291268506594839803163833616137834228505433880688949998429598009407539608493699 13978086832688637244881737532867904334285157134249513749377597182637583228979196954505578861368847898145011288556267867242557799338919555830551403661000190803210895698312326035719 2347638000738473543225287852156385274909451251579663568965399969153956834061441823262960493515015895363301737150320365319418718988753239211036179074959774502478515498661632864641 s88624.down (by decide) (by decide +kernel) (by decide)⟩

private def s89388 : PLift (exactAt 89388 = (8655,365725476)) :=
  ⟨wheelJump (n:=89006) 382 1352091905909125105398419733770044041745438553531050675239354167182108295336418601761910443562534092502161851031862687462062923426254996851928303241823690320651985937995235971809385871639034220266586637824 181931948660021162293171856391249180694804754153744219595222630066743974849422572714291895160374281721791965931604789048951318304214923196051402843628553430109225784156521817 55261814508841053802323498802923334102290511055967750242780246793350789679723128448238899734037592089206234350068570936979865714878263158402010849017134034123832432360281506 s89006.down (by decide) (by decide +kernel) (by decide)⟩

private def s89770 : PLift (exactAt 89770 = (8691,368949872)) :=
  ⟨wheelJump (n:=89388) 382 385141860790836768704348649927059023989006324642099873162663977443025956806559141835535156728234190253364476576333241572784380061117751084327872710973915468938685947735311280262588428649993257661497379 18933933614023793944026227341170960170465195136976984039330178281322105953218397636435838000013937520627122492829023353161217842719757408985135794795825795948543907087883885409821 4543108358624544184171970493949670622103644639262618981432899223734978554482592585630085036282799365103875382129476391258573305258983516382358889670151988628038660737116554172031 s89388.down (by decide) (by decide +kernel) (by decide)⟩

private def s90152 : PLift (exactAt 90152 = (8730,372458339)) :=
  ⟨wheelJump (n:=89770) 382 673366799766573408271976404227070568973530529413625342288450933214354657583297384345613731589100947279194004221518898639009844479823311706143583259401450839383444059587247363384414469564207795305982143518858556677 16145341567561357836269425323108520427738414890899318801702419118429769835163213782636593182986641394430430370690457469808182058414891317970617418354122631089124479078590576099888146782046214769 4926273082046905972424647465030402185896321154181678226876905956405727690324710757855411405172614896028843747101605263070839857697833103998126729703616020188777726486518870788381507128866459362 s89770.down (by decide) (by decide +kernel) (by decide)⟩

private def s90534 : PLift (exactAt 90534 = (8766,375710863)) :=
  ⟨wheelJump (n:=90152) 382 19435330915090105622999440695588548316284568484516640355046065787195355128420567851340139755515442432177869299671871612382725395272314417310230405389708185793417546511478642723411943170494366287400492 25884193139917101732108339393100746448796771821441893150994065251084573219576722092518837010358340832552209949483963045372023759222385721441687442362052679389708797859014784876681 23118496779402500898324702554052769404087863577807287825923292376837453278226192275351679578611139107512385704704116238096712295266459218603133509060458837239033019622592614570534 s90152.down (by decide) (by decide +kernel) (by decide)⟩

private def s90916 : PLift (exactAt 90916 = (8795,378342368)) :=
  ⟨wheelJump (n:=90534) 382 146400266793539346628295596355092598876943528103362081860888904109597443714229738343886914448459359779236024562375738275008363752548303640106322314160611513230478537125822419677861235726458961428032689407001874 597545620315009097991171122408183779086572152609244905498964691575602372378621674451820698525300593840471179994003011242156362117905908686260449 245325775525192874779667537005163349050725090894661992218483982235093903848735734728635872902391057934442671243877016445780457986087898838430579 s90534.down (by decide) (by decide +kernel) (by decide)⟩

private def s91298 : PLift (exactAt 91298 = (8829,381440454)) :=
  ⟨wheelJump (n:=90916) 382 97983104592274437638939588977721586931356462446450176904517958106487938026671832887578209874353750505306503061807788317363260249159617871065784347842489378495914869959229205546698115269096050003179670272 4235301259322403198100275335634317415779778077781421906217897116530857035206302433258771964656269051952428380579966172824990972103096854577805055918737698945168126509189 3518198204214819186335886586205806582594723532540573824499812276527456505298046619313109371542733564889823943092112870985504351459002049685683401450589607273344071441302 s90916.down (by decide) (by decide +kernel) (by decide)⟩

private def s91680 : PLift (exactAt 91680 = (8860,384276197)) :=
  ⟨wheelJump (n:=91298) 382 70524717418307519733325014241850496561074597202069527519958965047367508340508795150157541960985720396864600899160813522087624401329847621619871159265454283892005819784347444985969041387150744703371973756928 6316143102666933592620402322660450067203477310221754157198911111258299792904681257385530246554789226732251481961984806949783846537881632193913789184784717 3686640351776951797046814968345773329585187770646630982406515888022185778915622088167362152751749929166647181508368277521467112915699186169610122006013908 s91298.down (by decide) (by decide +kernel) (by decide)⟩

private def s92062 : PLift (exactAt 92062 = (8892,387216221)) :=
  ⟨wheelJump (n:=91680) 382 1651498549854748508267709379580246477058432638789348799883115302118355914896926301983467983532138868329785850370641391216802641392229519522603593863528271496036317906719196623937507119566645583289377580893899272 664384273599032900296835644739290844245496258647962373031976427834395953301759778983805266360560751157920597647805671600650832209841057217270063985884826551709 372757278080148394966497399434729348330294946550044132498289226184649372048631294438428068577035790822310801548844455809613293886180189743101980844213323784616 s91680.down (by decide) (by decide +kernel) (by decide)⟩

private def s92444 : PLift (exactAt 92444 = (8930,390722473)) :=
  ⟨wheelJump (n:=92062) 382 2034248362315067810282151768426227881314786095907107007907169506189493245701701051562768950614823687987378745742265327570131903117417723297356257984148330836426784873118141784395191644585348399571618585599019797 470166086944805966732810837940851199634861822821970106781810666767509407795340473052350159902768011469982029035191119464230032279549605063477394106671365902110569397066547465367435850423363 23654024914713375298001170978043539385546844883414726986434989055412124000731855006539134859097431785451470488536837487542845474417501757440557137511204341712843954553503160211959434712010 s92062.down (by decide) (by decide +kernel) (by decide)⟩

private def s92826 : PLift (exactAt 92826 = (8968,394243141)) :=
  ⟨wheelJump (n:=92444) 382 979778166496512225914879956110746131399614864411546890257758782108879994902867912428949696285863599658735730924537952293327102001716554882608739395859278348444490681868192925301703282015289144821092982112 549496486367805421341360780247285940069047031873524277027011445961985469238807502025802861954923911415970370438449816642937994058418869576826137904156291683555322790499450202676874329845291 514213055700370128177004092705920938853667306325190210239527603322585654660589969685801699667237897926768970314729822813477688897111328700353848735528591396936067688312255203604918678029004 s92444.down (by decide) (by decide +kernel) (by decide)⟩

private def s93208 : PLift (exactAt 93208 = (9002,397405707)) :=
  ⟨wheelJump (n:=92826) 382 6421183437051122355647638013345496526948633660721961670862657411031700074159455394784559754076668003689272411168709095906223497056727921111544117544897424328675417893790128485539185660632660634768931394422272 8532026921429504600108153973248600444232696108364947461638162652299174746002444556270660545557367408474532250255958836588276419269319978697444165140260211521603367077633 1104833903455405384837072077567623455467212296728207156214275190493433763690695882556320080023744450521733828050698732791254532750634160251085728959677603274351065489846 s92826.down (by decide) (by decide +kernel) (by decide)⟩

private def s93590 : PLift (exactAt 93590 = (9038,400768049)) :=
  ⟨wheelJump (n:=93208) 382 4939082788083863644014026386543826907750008742631027073587749515336230765358649935068795480337044169367452738331254406895634433941216890379265452996426263305843063120615040560109677898015976680865060707193784361 85547305408820563249855079067592189313355128183583369621728246592635414787788936000957638726975493971225460251649339667827973258222897814945605726358145073291792438992400994641043 71310061156168976482742173171580909346556344556273096349511574642083438992956823819703121109371760626880592595872475223276277921629892911369058036712284398265311379270763471237457 s93208.down (by decide) (by decide +kernel) (by decide)⟩

private def s93972 : PLift (exactAt 93972 = (9067,403488630)) :=
  ⟨wheelJump (n:=93590) 382 158524823154529782425901444043815549061517338670758382344240471547307453885406488429808404013987356984919641915066416985545025499788731419796633882764475149168798465696510174584565186645842898895700493654 1569050659599126734861046911889707023572101718827516343255072850072174850295064203177824506758085474574835491073384668621476663698325516744823377 1168159254349882310639851355132488658534615601099639409952346643479318460343142899887415468362578201811161957444470589840315924560820146811162405 s93590.down (by decide) (by decide +kernel) (by decide)⟩

private def s94354 : PLift (exactAt 94354 = (9101,406690488)) :=
  ⟨wheelJump (n:=93972) 382 274949825812925817694273308408745618050868884165631632366131832722923763597424428206820934477723931306292857356854057503369232712280823422667647604713415538130363528152210061113637605752564737020142814725 12982999828874598923904094975056123573068683555131240566477023911128685774713494294163976761572163594037321114693109915429784749806714919759396182629860701608681449336369 3125425846399457423112069326507992444868497747093964665881103523643719869484721039706910017265091363635084310611036440831357509631193845524546355128873743079427044095567 s93972.down (by decide) (by decide +kernel) (by decide)⟩

private def s94736 : PLift (exactAt 94736 = (9134,409810447)) :=
  ⟨wheelJump (n:=94354) 382 38631731585906515010691784362182649442533140266151984874660564428457227249873045412203414497528167008828985053613184181437407188643124288880742202900366127022239594915449723170285247378934958247006462112055118 157016427691072352243137010554885375390413660179184805122756266252531138867803942775061083806507598005876973209300723250348342845634626393612426264878254601013126663 99627894331117584639355705180236025594961166900261869753920163243799978212738049758916194442631042131484458104056854913201158655972989099901968243832477439402463163 s94354.down (by decide) (by decide +kernel) (by decide)⟩

private def s95118 : PLift (exactAt 95118 = (9170,413228155)) :=
  ⟨wheelJump (n:=94736) 382 1788908523167389140726720137545817417163996053883503796047944674324163632712371738174051247288440384349893438519803071737874533247916974031674342631919676995915653461987788721174107078625543782818309411723806825 154012735969896199153820731286522777781396145737388211088424487104016676783833212589731430944242188076928541872792321455154297549154792008152187080593484991310376304607110713890389 91441104360562109386024296896422313301968537651696100100126810444534444755137628834428616724832457468995624672195323527790684322812187488038907002266359348383056165286138608833810 s94736.down (by decide) (by decide +kernel) (by decide)⟩

private def s95500 : PLift (exactAt 95500 = (9206,416659447)) :=
  ⟨wheelJump (n:=95118) 382 70328981168908693607151836211679452377351782870285271931185613991800587667047207557666788088170696322614279270858420321198333814926947345629658773049855993018468494170251938228575700015251221518318502444324 177654593840766285095375301596779798337284780865710320153165508909529607193751860095857864681643417913388749678507073843348243427137396348664156454493058433574044596429465761660809 14925513515175451234608252938068098771988528880757304119643389055379449291925948931789817595723135183980985747010903612555732844268508843278901513451101421400237456685939310043064 s95118.down (by decide) (by decide +kernel) (by decide)⟩

private def s95882 : PLift (exactAt 95882 = (9241,420008790)) :=
  ⟨wheelJump (n:=95500) 382 353370231334497378374370008262666482832408632662772577397187096973865355151105245845116407842376519018603219229434026313772663891787367657025212406771515737670922251795212389947957651358400444975849013269 2143852792919951463176771929653372760553569879254423336900587308996620797330867930069675371962063606994916536351432919760664668145423186800358471825860088857928327288890077569 990849862688672810226046880228608795306845156418168151906750303344090488271845017485561820052754816596119821230244809683068333948160306327387633175300417597861166155978327876 s95500.down (by decide) (by decide +kernel) (by decide)⟩

private def s96264 : PLift (exactAt 96264 = (9273,423083112)) :=
  ⟨wheelJump (n:=95882) 382 251101319732006840198193664307305127773144156786485824268772831506235596011274393718786269321641675826745903799749453588070144539724744790414028382836185082554533263540961276816866805113239836010597224808453 2774404718451762213041050023697867946287585852107963461143477860412295578747557389647553869608422653578338338802853467655990322350666134774924531368254573462731 2058149874430406824603303409345360151558176306545655611209731694776731303755436234904702404333240886908248838572793366562567097025175546768365025315603373489723 s95882.down (by decide) (by decide +kernel) (by decide)⟩

private def s96646 : PLift (exactAt 96646 = (9304,426072937)) :=
  ⟨wheelJump (n:=96264) 382 602369372762229143325039320282120956743749852872532541770723476493980568588536041726861583003920963287134867635182680588741418248313797129243304308574397896620717129370789470948319225328910740153986854163712 32568543895673499911931802575944097689964156506346521281407847802246247566336747935049542078630365816392086692865494270719246713094829246307853066828310271 15135849012887328623033570976341103332068205589849152373142375037511128223577344570567575524758257295885227619477241572099244761104490243398987766453702438 s96264.down (by decide) (by decide +kernel) (by decide)⟩

private def s97028 : PLift (exactAt 97028 = (9340,429559293)) :=
  ⟨wheelJump (n:=96646) 382 117955924714422089310236485385333240725072987744757504256619717846724282710107391377756043625831339079044656279470132597439777644635838966198550076332567323318613705819107456405467899918048487299802532159 315124404504830864844585752414586621780426224904533893450642946213709457688167848396947890647655207152397304268399158537305883025454411722276248119832980241817634751997412234279337 132496967930896726881842422858397871407674129399143166891447860528074366205447075245663859302618636741542329368123504395052370047746580632874435300476913086916591384560267266416296 s96646.down (by decide) (by decide +kernel) (by decide)⟩

private def s97410 : PLift (exactAt 97410 = (9368,432281815)) :=
  ⟨wheelJump (n:=97028) 382 2137361625876256879353187325373104339933344217051920079946172964592453533428148320890632626930364346425364527248394559411609823214883188363218095440138208341337340813904102815649884784251902397737602559345625349 45579196057866517795291899792894493276295279979354040756100396507745519520093546276799003079570739869631058001852186264515785984758419899763 5284875236733366382982992075444217184004913384997749174519160882229336017222937412534015978931508522626730002116180341410004577838151628180 s97028.down (by decide) (by decide +kernel) (by decide)⟩

private def s97792 : PLift (exactAt 97792 = (9399,435307090)) :=
  ⟨wheelJump (n:=97410) 382 2704183621418377778976577760906656550816008193700420725831722146522141636128104159880314861220879490142048676213999287781736379619113571270470463898319390227837979917861519351148103110884213137080623177230 46934236464841783551452696531135263109431492461523241374105962501720386478956168704103640109015923391940856471020462406719820469743625598049110527124019061 31207125236015742600536084390404093841570636437187614096556841429287975540842922935264149141067925358002843784734308136552226233026731925163771669122796339 s97410.down (by decide) (by decide +kernel) (by decide)⟩

private def s98174 : PLift (exactAt 98174 = (9429,438245832)) :=
  ⟨wheelJump (n:=97792) 382 3039953579066400245318007031584348499179417433623671037700134991276417213195560579068452196203179763944307745273595532098782603556674586395984190796852419610113784720807545404593602195406671312476246190221231625 538517167678141558242837764751316404211268981250423890835341157257838674854590560441430894834121816422453928995469130602669682722808874009932797718849 30412956640875819502120876427775447283080863500765009887380975436258610175032833692057790508749111063142423452429174254341828828208795298949502859838 s97792.down (by decide) (by decide +kernel) (by decide)⟩

private def s98556 : PLift (exactAt 98556 = (9463,441590442)) :=
  ⟨wheelJump (n:=98174) 382 88635778114440172339352652245618650965535135919646287683979869353337650882963320600061258416821947793824687938812875088184322464987473884845023343304119687364219207737789689693313520310641361608370475322769423 57207789010387246265534591562282194657826225624112891753286329214038337089500341562487088469192306507888259656442330888061627845859686716455682364457468131070333093288857 18612637744674560886496891987000346997608225975290118407150062772315270259056078652740140238900512315395676585361084203236064487053174427492950367270746401844614771037998 s98174.down (by decide) (by decide +kernel) (by decide)⟩

private def s98938 : PLift (exactAt 98938 = (9498,445047139)) :=
  ⟨wheelJump (n:=98556) 382 11557916186510945651973522709051614397009699416951331388129504917317351108342115555467436896466253423607218256056808639889672656715231833395069621695249778633262743058565415385266198433844370489861109029273633 6467761427152299589848847830450682782048761747197508099741047881095669635226871467913561996182650342923547723044982850121555935950555263595015065625347391723621701386061738367 618263917602796107710019891767416354003759837351917304625309011302038846752516444415536047649761621780471492066416836446993219322654762528603152868271487206319511399261673710 s98556.down (by decide) (by decide +kernel) (by decide)⟩

private def s99320 : PLift (exactAt 99320 = (9533,448516224)) :=
  ⟨wheelJump (n:=98938) 382 420822545543336237125338487634104195990912274702693865464865137692647585103389887650780887640055657634729140525737535196753708272290304451970818999822299360234598907312298469089617588389123783642311302891121430784 7330478432333705371718246062049696272775141081158602849989134319861585856706440373146300315507263836757594354277558884914945495930352109894657438914232920658209312944577938679 2683466200895825147017817529851446047300391975843003202698765157744313875416264388093846052406374299256742952320711035575691903686984904159235822577073850037831951267904320422 s98938.down (by decide) (by decide +kernel) (by decide)⟩

private def s99702 : PLift (exactAt 99702 = (9564,451601117)) :=
  ⟨wheelJump (n:=99320) 382 122548675707874338958697399380424673550858085063180118201139061045897350673457694106917406467492157252707697790649635237925301860058160706634187649719927843912023837268544888891389246211174278821004511267 85945479827158526297583226214191946100312282781824296540453313695681619235897704879893780092861921769263916401430082407783966765209002424986294740265262619 75777864116630051690582105852971859385750572118543545550356741017065986878164417484844742560934621941285941065882313798237577208285584387390442966394144325 s99320.down (by decide) (by decide +kernel) (by decide)⟩

private def s100084 : PLift (exactAt 100084 = (9598,454996777)) :=
  ⟨wheelJump (n:=99702) 382 6586727892474763937000047988116949740813352993379844714969051430762505391557402050656197112915078522962348606177915730189700745804989309304738194999274910857062221208620323498864562914592933432328851936488980569 95748153323491088842500569785450590723307505297858035186814422006513575804853820721527949904217329240694577732204401061538418931016551750728322885811675571751145817282047 63991662137958270245338720082748167816740505441770564310717858238855798016301859083969395027613939431841983181482456402282180675124761587246167650913661460042576480031678 s99702.down (by decide) (by decide +kernel) (by decide)⟩

private def s100466 : PLift (exactAt 100466 = (9629,458105588)) :=
  ⟨wheelJump (n:=100084) 382 1643832718460669116748353256266246482564224655102173948885310170130766920071311865720657733482867448214801160943729547180049242220459153672082900510236382231290122507247051535806652160396668410758216930744807942 109195338040821240348144235094694001414243111973037881576183775334160814320173445344301544147288890842620080378431683489376351002989425507995437893236306469 105087275208787178851051740132621769762776087209352947677931934680261427320321249005236494878441636051804265583464591379408915977726608686947760351489862793 s100084.down (by decide) (by decide +kernel) (by decide)⟩

private def s100748 : PLift (exactAt 100748 = (9654,460620537)) :=
  ⟨wheelJump (n:=100466) 282 51947493576982244588934743363899840419864556093846543434376369767767091236867713506491522365684910665965975788003074183163051295062073085480116422144 116071402066144338378440537231121255603321563689492138163520492852961157551624029071506678521740075580898133679046081865871481 60163979651705037027858135812618786658619421062263668465002915624295187537895656853007486252330854745297229242225131868329189 s100466.down (by decide) (by decide +kernel) (by decide)⟩

private def s100848 : PLift (exactAt 100848 = (9662,461427003)) :=
  ⟨wheelJump (n:=100748) 100 1438966909145637005464029145368009172846499462203836698 10665187944811228730809394050527253314683 3348504154701263953058603448403281343408 s100748.down (by decide) (by decide +kernel) (by decide)⟩

private def s101230 : PLift (exactAt 101230 = (9696,464863249)) :=
  ⟨wheelJump (n:=100848) 382 4822338259070903990663715128637687622650447217606002873416533212057434185467527961629577576774183494369429840530303543292504677393326334995518644916716702772454816195750342053658687728384730471101629696 143408008840120836207161323509330095726903351924070082033932007573280019146576486511896842755959808433217576927099916082107052660223123346985568910733661846549217638384701 2731766905166641558124396992218718688819468557412130858909326634212618514581001851673884813785920828819358741085622065529518031638074293493855640164065304758026945324542 s100848.down (by decide) (by decide +kernel) (by decide)⟩

private def s101612 : PLift (exactAt 101612 = (9732,468514951)) :=
  ⟨wheelJump (n:=101230) 382 2630070714437465843310041128035948351889744048025874277344930363680763169250842429813450670017341105955517748813762679264825550300066672662433298787354241583586577909165096661739488188286579066705490091702289670 1670833789609103285742795891113232927446329641361100723058740726077695104052221140406800570861619181711534683219699308643108140761489242817305129906477020554504068761150918529830591 722632222634848675214334374988207169004747871281333665245802959380693658057154893545795615767864385110403517269492124661155810909269867736675147330698255369031733814857783533697411 s101230.down (by decide) (by decide +kernel) (by decide)⟩

private def s101994 : PLift (exactAt 101994 = (9765,471874664)) :=
  ⟨wheelJump (n:=101612) 382 18174622318926990817160348976449620132396156814047649179633960722819630820487661936133929297699652386979177317659668365400593173188176562220035287442893482014925215751541096019273895872255372023634506050897561 1807191571446068228299027857898154066747290964115677297076545058692194968371792104195560194106723573706207818106617604654394399246745284452873203466077667883354308829 74931008475827820031480708764847597838977947223100894615795952255771502817096207695124648583847596908465823986969659891054899206650710624803077424532562351338351230 s101612.down (by decide) (by decide +kernel) (by decide)⟩

private def s102376 : PLift (exactAt 102376 = (9804,475859277)) :=
  ⟨wheelJump (n:=101994) 382 14542707425516094738710571935661495998240294180627807862260109136572812632380031231383541652035664886692498117756392721492018986988876140274807280184110142914330401391656641157217200335335785443524196742791168 2309565840685844251245910292822629581757741089480663981086395032113433807881308469770215571425164920662629681712030734402687715966336907780455520822954472883254723886831883258777883523730292316803 2047261989262505405837056910085175882313660146378007147155625743298534194850035730424204281675809453814452259244934251704854653876380997955845042340189530476558565880901116535947018110891416328631 s101994.down (by decide) (by decide +kernel) (by decide)⟩

private def s102758 : PLift (exactAt 102758 = (9834,478935805)) :=
  ⟨wheelJump (n:=102376) 382 34526154451661699543346005725769757104649941006655483992816435351452610453281250394188279177060146454266167215580041272439392220709642299434122002572857628741714001619113741680943035559257691453591279518803628549 2129038241086740700122818080872039367969995200992629236949546304765353100968650422433915665421806428880609088203388385445486541496015122047637488882603 967070574797266527632948823723252827530580053536260427543757838885510927553365039904064051415566950631510336854480524993498466696531786453204052218636 s102376.down (by decide) (by decide +kernel) (by decide)⟩

private def s103140 : PLift (exactAt 103140 = (9865,482127052)) :=
  ⟨wheelJump (n:=102758) 382 10650065460535467177757977372684345120721510803053968550532595395598825139575827131277183436761794739917979087673085791136127686881247447390243142274671841118269705776457643737773123775701263344900649934389248 245783193598168727335248849596351835901267058013022559886889618563239012026084572195822199002474427504595487374655907323474730967499703333822074825437489929 156359118214754978544322124006636157478598088242643796136983290898398694313924423976433584607297814770424628382110975917318127534996863040126116436522855277 s102758.down (by decide) (by decide +kernel) (by decide)⟩

private def s103522 : PLift (exactAt 103522 = (9891,484813850)) :=
  ⟨wheelJump (n:=103140) 382 2011117484102563922659421496085017568981362632062131582262383650197376945006046220736338601109022789361048045786197712863022854031699179604710153440075379178289676718590590477416721910959737271963199415513580800 23485378284499304877686553435971102082866427544226359000913783140058717981672573099185915850096106532376963229219366028113293242721 302735268878316526309011233112760065203616592639082594936727383016345640733147262296173925030200514554574092037463067601231738060 s103140.down (by decide) (by decide +kernel) (by decide)⟩

private def s103904 : PLift (exactAt 103904 = (9922,488028439)) :=
  ⟨wheelJump (n:=103522) 382 1039405264601503222312258940479642200813722349702993131479855370502160228876140995111071897695506580539655102195510472199730344997646082721947053869706490522910742903580781946931886439551866426417825122560 308083508096705546907075795678791570673561261782154441795443959470965380956398393721457159445710847993945488625662129591276539731891590494468584485625026283 144321547269377559669058596155120700373010753184298093359483815770374225236150477509475133825820561680148844936191664869602148153231754206249435729317167199 s103522.down (by decide) (by decide +kernel) (by decide)⟩

private def s104286 : PLift (exactAt 104286 = (9958,491775351)) :=
  ⟨wheelJump (n:=103904) 382 30201545054887612440470080205545091104118625729065344045643280908282979518258143955715225069393870010769751863386346578683589578384090955584263389961571869911494141419233735955773534621021506204248987141646 4220347502826410313629846806380439237563346170387295696559345268127416330635621295902202939424714202057750500353448588026378097649478514695985069316327039680135576050291405334460813 2019437508132494766987670298796193311603485589813143714872297804404208074451871902691263071661763144204734018853896458678120844291279567092868729602039572606143941829062623609433774 s103904.down (by decide) (by decide +kernel) (by decide)⟩

private def s104668 : PLift (exactAt 104668 = (9990,495118389)) :=
  ⟨wheelJump (n:=104286) 382 1973122847812450397893879819335271044246321080104222370431896715847704994249791834996392476715089037735926689331884441087619491952566019569605600164848125948123832227287243055063642691083949742378828539371717888 40524207308743258793642002732929145994821324146487139928399672754228323293913518879065526561754834119056602020271431869479141153216996663826784762311236429584099 20976928900369863003833316542228876841941142467111028418507535543805143504511751666278251844650463482584605845590595213585769403930627687885606069870751324371378 s104286.down (by decide) (by decide +kernel) (by decide)⟩

private def s105050 : PLift (exactAt 105050 = (10028,499102303)) :=
  ⟨wheelJump (n:=104668) 382 11845634662457000561517465948766864178045503768253389988795734959495050214591345811785940423199677477528732647225767415824768974581120628524184854205935887575107575898976572469291160603479707613515595304602173448 60254819888242625883768588992616524435165960311800549168719330599899931447687609171128443487433599246045497709270960615189001403411019176978055634242694579012713482509414805432933306246281793 41606210871516353273046724188770703026091610042494597835863975985558364484121901194091390839122265062811551019232453835290382434240047545259282565398836243990176491996379809279151900466029646 s104668.down (by decide) (by decide +kernel) (by decide)⟩

private def s105432 : PLift (exactAt 105432 = (10059,502365700)) :=
  ⟨wheelJump (n:=105050) 382 45609142726873524510894917750530338343152209903364434166294090411615299580398380134021412881508261745099300587818048737372102645788805190272060432904725739535824411957459091008941497249908220868858363580166 491528709594296173520516944503216574691550233548640378048909668047852872658606836004554570338073557387668784326543909183538602749820941107509062237354742911 273169554990275651231439863177720860019348122637226291403022400496235316537183035364390440036576980302850677283699260140597856486756342050928734992831439508 s105050.down (by decide) (by decide +kernel) (by decide)⟩

private def s105814 : PLift (exactAt 105814 = (10090,505639487)) :=
  ⟨wheelJump (n:=105432) 382 2965325109035954895877122038692315574410223805528813204215660597916329628260480898760913878964819593193295467130727172986152202407732957521225970574280124508017531870950027976481985597482942113248035037940547613 542430860212775812919660831200519992091340908880218921465073297041035617229800429119077137439841040137363165927955246613238845298948148452482938885424173993 187878810206233442849240911031570669025484617472433574867445660706170963375264793234106057764757864386845431901717537764833369980472463645580650193556119021 s105432.down (by decide) (by decide +kernel) (by decide)⟩

private def s106196 : PLift (exactAt 106196 = (10120,508819677)) :=
  ⟨wheelJump (n:=105814) 382 65494856209200066306297956219175232573756180331482018947095819322498657507287170541589543261217231376802797602939285382891053372748135522724460649007754427147708668868043940313083687349652460167824406462795264 5753703039252770542007204653246920405303761935334546495626870296280885117770642381005657875234762483961913285748370133420974757148430231226350244697969 2732845177526333186893382817626103689409808408124730777576814723741908581596402985244807884643889031571339096556911000951456835720010112037187693331777 s105814.down (by decide) (by decide +kernel) (by decide)⟩

private def s106578 : PLift (exactAt 106578 = (10156,512648805)) :=
  ⟨wheelJump (n:=106196) 382 32228651836751947387299910645284617963885425742821088199077457815664430104894760173189632680385644177185050232518218955217976102835828082274827592093895691570070904445167570818858191761064657561875070098073460232 9219323117199873732214539258748857607720231366787732211755372578663359059251865988123061569428119811206755250398526133327428928511570282494815125460499475609855868184674664319985913 3172041154296340141482743996857258874224252074709241472482295643058018131874911537407675182804070047365898186402986949976931512523468105192977327187277474684254036459135573336670508 s106196.down (by decide) (by decide +kernel) (by decide)⟩

private def s106960 : PLift (exactAt 106960 = (10194,516705909)) :=
  ⟨wheelJump (n:=106578) 382 30107465231638372516707923673999556594742039096845634349648148807912688186205409610284457247697791127886055313551777825103994798825034885139855938085209210117593470637442208683299117603020223265672808897029 120345182002742931535221044634086765332479008509176185055165989536204940548395989146805681844017543668526829358770236234258157188274495403638238292415029611338633947779025905177799181775160423 8223055931676535169246901094417399666811741539634393135746868582126686870543671680882978800764545038396193805473230761688194137121125468958057787233342463380069137662103365962568461113258556 s106578.down (by decide) (by decide +kernel) (by decide)⟩

private def s107342 : PLift (exactAt 107342 = (10225,520027328)) :=
  ⟨wheelJump (n:=106960) 382 1973002718886750788161554022281992826494342415066299624092272752991085023598397146536277811654417352245142384838801443851276212220061706329642003541059251241556040188119509281334591896055879840827269233234935808 848817064950359656731766274856029945467269555023581748292957870435814496984542010043132007899540795477204017603363954346425702239859299969137976019315751481 112046130349880963668456524597802617114637820255899652467627115998410159587758283398340471531068535145454539699966083464807303499728501368001536010321030127 s106960.down (by decide) (by decide +kernel) (by decide)⟩

private def s107724 : PLift (exactAt 107724 = (10251,522823822)) :=
  ⟨wheelJump (n:=107342) 382 694293379438774829844063256160254743398075030428790359535156835292534859899280365939212237669766733046526004695372292154018451834723215906836365823396555592936041924470520425990260392018969478145441792 66473247133064211922920026050357630396399360269491277667037982354497506577181014759224217096567281639912662826884055045458076446109 35701560920904374639836814682746574538901888184333036826280833376463052009557064959175074878275303240147781482518226878391494695375 s107342.down (by decide) (by decide +kernel) (by decide)⟩

private def s108106 : PLift (exactAt 108106 = (10283,526277090)) :=
  ⟨wheelJump (n:=107724) 382 40230318668935642801366237279436556397478757672898796079265641081901680819473195833757847332203558202835508004856664882187188022113814964239683568082190236024040776144196841744089871086280549418783557551624 114436227360577465350514255206201113553966846899991896737739315846929792350606315701143010674607146660549208428078460786615712158989350274626416517590073397745213 97529130498476225061753646120471288974236594589389976550605431592231001491465630109696201711738461745925509264844914640236853514328569277383794089874194437269760 s107724.down (by decide) (by decide +kernel) (by decide)⟩

private def s108488 : PLift (exactAt 108488 = (10317,529958512)) :=
  ⟨wheelJump (n:=108106) 382 25695981087561557531084927947604857653120539667523050048467941848190779921629977652276104105773086948597275790452785362027426262875304873349200559318645746961997447293744545871652058602320063208278158432669007872 1493619063906837992639421427556871289576202490493575635742664376993502279199500120684832304128139133513900035251561073590083665248907901384690557072645221934712988055071309 1109263537488142797009987244992742429423457826288766489144280316837794524822622478877972182395133658937433428397371206229214478745782603698948837764243086227054630182856636 s108106.down (by decide) (by decide +kernel) (by decide)⟩

private def s108870 : PLift (exactAt 108870 = (10348,533327365)) :=
  ⟨wheelJump (n:=108488) 382 57121604936666790902742822110516446525642891619453923046152825175436361416151977638450502718815370975749757221157205047320273699653890586235532737985053149885853467809304557964642953941796023768572521086987 1317417278386531081230606415732269532269586190834324463484277480418691996942048800044191818852175716646087907307923707496482640803572108482361711958271886619 100898394001903259134991554544532501568680497248722093942102031434767027146760217259638470971557037350951450074964726986440650850768802268990439305845381753 s108488.down (by decide) (by decide +kernel) (by decide)⟩

private def s109252 : PLift (exactAt 109252 = (10386,537470717)) :=
  ⟨wheelJump (n:=108870) 382 68133622241742240451779022357188577410485135320079650133099896118353173822353847039969108694491481346342463655654845580411583522074707441668666990187007380610375707956326651243591121722190426536436620993757184 267660644367040358154195007582502896951866303162030638367428206814122752532373567311772680696636214034521175451076782466369393735874465376882966980247370740286142958410651279529128742677662399 92212993962363005734050380505438161006422082017950417884797706346128032575790783267726393620546941629437830627851251881979791435771835708084020313928130187289445929495528259638685953000682171 s108870.down (by decide) (by decide +kernel) (by decide)⟩

private def s109634 : PLift (exactAt 109634 = (10423,541520276)) :=
  ⟨wheelJump (n:=109252) 382 10363999149918259320323851738360610406808302393118061770464287207830668906954600651891130113364348618173823250662576912899513802636488768203846418931447438276385467746650723258629686714844050805244912873900032 2822371292535293852152830185657613760060407897366896894401422736678506671644137147751316036721531298669538526659299806482741369735855220315785775229713806166201603170613670529997576743831 1848447556209873029137733230618800898709467639303309648404169378239184164656077807187506200360135245005884380174152092247342852407445360959127137817758129631529842712239528023439125530 s109252.down (by decide) (by decide +kernel) (by decide)⟩

private def s110016 : PLift (exactAt 110016 = (10453,544815056)) :=
  ⟨wheelJump (n:=109634) 382 6476649363532128346923412502366025100486960885999564571545993169915545915362715976272012248983159009746316137884585635291427240723790345384894056392934110006227150635709398004649320736676722467463089221074949 16639884239219054720764734494136806020444641716870360432556822317636931981933539153143455610136204593546064268227174944587053527794929175737601581952083 10258196707409811447171050690938908071311484686503141540423168398196201720176923168711515953067772357321545349414563203829498997031317502332989705394947 s109634.down (by decide) (by decide +kernel) (by decide)⟩

private def s110398 : PLift (exactAt 110398 = (10479,547680022)) :=
  ⟨wheelJump (n:=110016) 382 64357747613160331167741143114695787353445751088654878700882607600441069834091627367896349083550163143844329721464364644036848060526562710230080935057412121259995055524515485313829853022815440937504471477421568 124679085112815302424878602099124140729254767292652734661447502315350364502319860240127059442376158823518297229269033877179422180433 33029980696186209402242795528516496994117762339401528288303175664096006083029643496714959826042919947525240543446796658571179383119 s110016.down (by decide) (by decide +kernel) (by decide)⟩

private def s110780 : PLift (exactAt 110780 = (10515,551661162)) :=
  ⟨wheelJump (n:=110398) 382 1935737719555611964862775379642956258324258606719861561730875069547681410032444938075046171719179735587772887283799498988530893526746544786584915538417742867088128342200867243990992357559942538742423114583317493786 37443076961243995078902871565032092614695213843085581957919898784977079626805929768112928162279874762720351120842588862462682756940153524210201511955694082637281677157652302460124157 23674995164575380920097132408492050627238900704779747437869736519446982291606833169399896589518855753429569874312885957388540359694538049637664975985566115094863199411224688270510660 s110398.down (by decide) (by decide +kernel) (by decide)⟩

private def s111162 : PLift (exactAt 111162 = (10549,555434262)) :=
  ⟨wheelJump (n:=110780) 382 56575988431727635664776420030649191788059375759814417923927098128948925088529306143695450018240299786798979677012492712234516432002693322947061734546312389586280185372020867017473209410774769708449563740867397 3447093408629399180095445338447128045623455996422027009619872248909135103715226030830490696105068492075648598067983955943688186921587982361601610626177613515995067036661531 2229655124793619118523404267675115706776871380386447932251112511156094070926045316314060678250247177667257549038344684529242389755869184434258248439143080298853465974500073 s110780.down (by decide) (by decide +kernel) (by decide)⟩

private def s111544 : PLift (exactAt 111544 = (10580,558886605)) :=
  ⟨wheelJump (n:=111162) 382 44947450715265976875086512252760012208016541787668358277555507742285191111824246942364920478112742144962817188415280735329450725747140683238624384956575311964184842547829586122526144172444215831614323758008582 2813925647597095195184053941562846967615053905386079608813961766665756386256940670065014891571646776647130333543449436615239864696083889783914931206679764633 815057988417268006948422442667873576165891810605858662184666673617392223327806636072265657607978939263534547565057095269040879278735612553718246179875616821 s111162.down (by decide) (by decide +kernel) (by decide)⟩

private def s111926 : PLift (exactAt 111926 = (10614,562686111)) :=
  ⟨wheelJump (n:=111544) 382 30099358483066255496433499878883929310509347950810045639241953256854431440732832592599301594826995347730790689297511713371961711226532619240073977496599072390588546400290659179989879046714123109631925814693 4369513383117960666009104012266660956299877685840678071599440707354145081946330441367393701351982073902355753907542134706956165212445920624121471387582646530076419400492897 215905675835843802556543071100384211477755941988869920788583979162721379144448928017180050144464640812852118574355353678420570875596104683903668686894458967128825068574090 s111544.down (by decide) (by decide +kernel) (by decide)⟩

private def s112308 : PLift (exactAt 112308 = (10650,566723239)) :=
  ⟨wheelJump (n:=111926) 382 7705277199560613994858503715482316849417733213520542343632453063945647427733782271688262386700237524795049233500288739829339187743755673442871561143041718706741954817846008312213114894759976953880079994934793 61903200536347213724819845381273497075442283410613483738322250313076460521106547911801957384768688730869007312807244068864541411504260521670161015797786102313566090979239176164191901 60692958051682943608650505875049547149802702404432463091100916775215987533761274956361075789436493641424405162658958497348050930672356831061861013118141046008921618084199237008915802 s111926.down (by decide) (by decide +kernel) (by decide)⟩

private def s112690 : PLift (exactAt 112690 = (10678,569873293)) :=
  ⟨wheelJump (n:=112308) 382 702413609445343049374008212284116955659330986952143435888770519809024988875834333858126376857751648113223439268372656566819834873148834872901425063571600143118989098235252318344469197196285779614888509312777 2706902490248157031915848461291317346368583561780306041864372606602590025856300658063803231104542545553107949866116106094069854705992156059023 602281414243098586460443982220369229905305914984516981380557173806714378761071244193760718421018257199708814009797236257953883060286953662232 s112308.down (by decide) (by decide +kernel) (by decide)⟩

private def s113072 : PLift (exactAt 113072 = (10710,573486431)) :=
  ⟨wheelJump (n:=112690) 382 1644210108835361901454402726772398821402216282542152977701282027131352661153959387525891904129987727176874511202525542846628577476981134091188824884751149245239595181481123582083468486491850740036246533845091840 486967857584080020949200631479386340229359964581801173163328024619704038514018429851364161688758977233753262934208972213176893104949890394416302429484965912853907 94067564878676470692737871857628456948919846875996761453936377024901633137413800314904596550440465913510022300125389870705561070542703320079754916062581111344598 s112690.down (by decide) (by decide +kernel) (by decide)⟩

private def s113454 : PLift (exactAt 113454 = (10747,577676014)) :=
  ⟨wheelJump (n:=113072) 382 25709496388480557862018434227354424521400421796227945127924920866246223434210796814628317377961271886221346860828454247038468958727472077396292097515654114266599953039249892486181519810933943480623887374352420 9927682885309800968632680074232757668576348853954704640056188774342527718554933680582847437421760836870708144859148544334034596385422783806675527785532432167464667990264856624577278264803 4280231918365197510510748586341122579368627544733990669554691216648878579355346900915870581010699765630159829523332356026712958000597481600629981293383877710137036628084335778999023410464 s113072.down (by decide) (by decide +kernel) (by decide)⟩

private def s113836 : PLift (exactAt 113836 = (10775,580858426)) :=
  ⟨wheelJump (n:=113454) 382 166406875742661982126554163972860018644179131230107987402817038235935415878838728649192801499398708163497683199456317873763951007818813173328341631780926127661569773704153406443721210201185631692152532642059 3603699189149642907299688220791217270247689838179440954939244366200601855038196762307938470991339820655355241780662280169249016669480111110757 2982246569594961559164473341174977984707015800866443105488998038625787512886289386300076490525985553273664974280851717643703313502292586334129 s113454.down (by decide) (by decide +kernel) (by decide)⟩

private def s114218 : PLift (exactAt 114218 = (10809,584735638)) :=
  ⟨wheelJump (n:=113836) 382 115624306101597474650810563666918213581564268720752448494012448360935586825773615190352291113301311138679179291976040476048155221128009836443107896317585826660088678461781010998247200985168480863256019264865536 8697100740285246435185282107441668396822368688720440630339155586989317892583469095625353119924710031529988424756028688177557418581013519381225355352795681648424988896845071 3978782228530245779353780851844607762588541601395090706887873395177784173226904602006948893682064509541309983823181898959279310846420830549426752060650984591900867935101534 s113836.down (by decide) (by decide +kernel) (by decide)⟩

private def s114600 : PLift (exactAt 114600 = (10836,587824639)) :=
  ⟨wheelJump (n:=114218) 382 176764650746471201391573035532259664101009372924193794883142537790431237661977213575965196048608891698279343355271331018773597571674875673342075615637059099799303318664729050831249583987948665562144638976 37866870480977661395206654914527130343254224629352400179337717090759580569179364190776811113947358816163732936848309178525970755917637091 26915008942471201380967761090381109482173528873739365326164788796448575352055960819565624603495406840124423995224262475835958537004895972 s114218.down (by decide) (by decide +kernel) (by decide)⟩

private def s114982 : PLift (exactAt 114982 = (10870,591726737)) :=
  ⟨wheelJump (n:=114600) 382 4945503906000219422705380526870331481707593549217952555774093500036845573109556818204610313690125883825354917901165368981074943602546026325979857679033444640273677162496921804794581842215246593564920857216683776 10810564933922765846833233962519220460802564674089700550134963566892307121479748371765414335994651471392388028736713280914133958382811587723922534448453549933454950149389737 7167944504755191399656046190373256304477481246042054092419833602637479398432601197471637187565738837673197822675259687257326812240246648846495425902264401349676617978001594 s114600.down (by decide) (by decide +kernel) (by decide)⟩

private def s115364 : PLift (exactAt 115364 = (10906,595873575)) :=
  ⟨wheelJump (n:=114982) 382 25376674819579282117890060422963892613318412879973773219839264552225669473184969002345181122679136427307380274225757300868532513629967857453259360935250142449188096186469475603290213512943284343798532939013 162523616527218246500560418288638543908349736478807617240275520922132035924398348585388076175310853216846466762345639460223120871118406038927611055773077101401173047032168931476095599 28361671260221241940015780242174229936394697379402820540830908447097318380195575167246879560629391196688618217963827249667022618309672361942637290666552293080640481482904800514096000 s114982.down (by decide) (by decide +kernel) (by decide)⟩

private def s115746 : PLift (exactAt 115746 = (10933,598994154)) :=
  ⟨wheelJump (n:=115364) 382 117575890562051837304528098643564549650371514459989146016283192077510072161872706072129762867206318301507101003266706455563694431980363074535055155141157710753037798640740192371966517133509482424085854229 49833821949654451130841053871584360809353634672065181274004259270329233212005532980364951213914917845888240491704696983504438552656068993 40667679464043236262946456681389277016703707006306857621248500155549671073094506032792362302683398117684236361630628987041294289047876109 s115364.down (by decide) (by decide +kernel) (by decide)⟩

private def s116128 : PLift (exactAt 116128 = (10973,603630244)) :=
  ⟨wheelJump (n:=115746) 382 96521642237073223249489391608615353591136621858088936431578896908496982637254138648496846987781911888518183153179233072547713084386826270731811024023080916032525632663723465391042783012804741835922250637049997 36615650215362055673644902321662301800089346092994967618114762249472046428781234460429198437458156450168371986567332431129172600843333973691490120474064550528404712884527449349796447808358942309633849099 26793429301444794600652899823557066067529175038339371519492466498105184549561239468325486162312384659305765161316890300267178402514636522970588757287992727306877815611088703761504619022228941097526129986 s115746.down (by decide) (by decide +kernel) (by decide)⟩

private def s116510 : PLift (exactAt 116510 = (11005,607352546)) :=
  ⟨wheelJump (n:=116128) 382 43067644556080161133565262522035550218349675037845180717894442047855991428471760737380040710061037761758053858666291379983800538891126977859368464672870396009144817290148909982829275610876173386465435670519218182 1262307990861365138398474319324247105272867986207554267118305973066624933501637898190882251902974414289803890815631412309773936019086310310034523827223910098162163 763520628727271711614848979432755900342664223770889652780836280154025908689722030868163540411757803345690786591172130560362542371653088814631975675644036606628598 s116128.down (by decide) (by decide +kernel) (by decide)⟩

private def s116892 : PLift (exactAt 116892 = (11033,610620324)) :=
  ⟨wheelJump (n:=116510) 382 26130724719492185694925301814278994797697600310542261709254374899968844659599860005788752434092257560141403535046331380403469277890127447623230437508016384131656388979444931502390703941001471358281695614076434 7562075415510261680170181614703444176975602307067719098014018470871297440820669051945530707189265080113952437521965665752902152311503982659707 6071609331287739910585605099029347646887715608536868783842342204272098373392966462040770193402619229786376239659927992062479970140552124447254 s116510.down (by decide) (by decide +kernel) (by decide)⟩

private def s117274 : PLift (exactAt 117274 = (11069,614835176)) :=
  ⟨wheelJump (n:=116892) 382 371219159566309813688650386480673329703823731118991702126926467762147527746167380618958642824628431355015256153404420693139782550478757240883311516395314053410068272324387374513377452164322883502452504530437 291921581393471906263556515230078677213665790257271627089306334273903655688133992174759642612156805623538684450967817405560803694833626926092246008746419879625740332348649613211750501 37053462745480434333860364031285134099304379893949285894619523983214481052513527731037605534291401142447913296342706172538072626028278046700265665681656794729782942500885959032401171 s116892.down (by decide) (by decide +kernel) (by decide)⟩

private def s117656 : PLift (exactAt 117656 = (11098,618241467)) :=
  ⟨wheelJump (n:=117274) 382 4647566815353646947737965027190124705314588352768825068149692947675414445678036065600458175143998925210451704740235880523973886858306736727858962065006389044499685915421961631788689450131072967165105958896009227 1063221968091550472368293515407646969861583231967815435576148591241299193322428658709421345525329485313774595920557906599916558485468853101137602019 1016022766443890917343037341632789825229326015272952470560448724538666641670204540638588409024042609472975823179793510433452177600662153555914784044 s117274.down (by decide) (by decide +kernel) (by decide)⟩

private def s118038 : PLift (exactAt 118038 = (11137,622836964)) :=
  ⟨wheelJump (n:=117656) 382 160822659668506434637554752456050199444843503327623890957010326058403502943354160255337779144825132268164404757355084939907784597297108736572104493043530878859920881338600336017654430810424298873052016640 601783175994311215607637193573697631707489161389556759767078454399430873042903862492232034234892971844898983446467199784834497642500825013792333359145838581369680496133920662234957608143481006076583 573960229403973913231495330301524074054883131912675646788541632650952838293687340586899446685128384545183515330480511610597384913755130196057904533057727182767690993882486759990915504952553705717198 s117656.down (by decide) (by decide +kernel) (by decide)⟩

private def s118420 : PLift (exactAt 118420 = (11167,626383866)) :=
  ⟨wheelJump (n:=118038) 382 7705283552887529086678011740077268429457601788893112495192788597618627190580635322290516661769238242398930309327124898465336891634312586145664456928905122922710134397640845313941064711049347851302723658973204 151995901088083366506265612383722489484134236145962976740692593310519504473010234842977585423974720012686452886968007485902132121884489861530754082811173 113814335732000835540525548294728042410334007907248944573689807084958765369366480733888602584282592821988511103765277974011068557646196421856818720109344 s118038.down (by decide) (by decide +kernel) (by decide)⟩

private def s118802 : PLift (exactAt 118802 = (11199,630179764)) :=
  ⟨wheelJump (n:=118420) 382 526825913045640200977207967803842710159347508381097338827876499246318717823797962849779636178804662704195553921034814388831906197345597314343599838231229743997194547617335174761062421977692403317506725969959 2361888537967477766746025268181375041710638933684334106776840274005075288308067840406872161775156363612699234926466648026232219012927898254091811720541706943724063 738931207358055338307394412473786323200348179554355348028989695325179971285599738447169832755023945959373092192044467031940146576029815148554553342050746818980807 s118420.down (by decide) (by decide +kernel) (by decide)⟩

private def s119184 : PLift (exactAt 119184 = (11232,634106993)) :=
  ⟨wheelJump (n:=118802) 382 90296716518933694073796141440735881109572814772730372246579774684340971514956709981020039917221219983686439837453395373006996430922503004398959689514161162588185757117852489092816422465027103307703372548102 311802170359538174703124151612435247280300633986324444282473498944509242101030907230409601603709694838159852359292872589751909784462901660378961074978360749797480104061 222817967173526912158756389914361256714301573083926539696579037346658654001861147197907826038141246584647884127454692742371283841501437612668871253218170736149259124750 s118802.down (by decide) (by decide +kernel) (by decide)⟩

private def s119566 : PLift (exactAt 119566 = (11259,637330284)) :=
  ⟨wheelJump (n:=119184) 382 30098739161148217541256656206148863876519380447993204760994611379604046262591420567140623245371952384917367462339803754275323237795724599512132052360604782428876076349298574087656518544575363394086004524544 119470211569914297827484827632284405596530982625120746048381352133769065965987358249664945212767657199756538934564117834448072321790899997 71171240661391522875249035231202069010365968440335450494505854676882393492292880774824003915159716893255165065845277169830969938632503799 s119184.down (by decide) (by decide +kernel) (by decide)⟩

private def s119948 : PLift (exactAt 119948 = (11295,641641348)) :=
  ⟨wheelJump (n:=119566) 382 12250481113444661523333262524464249786474349103764877291568693502628778019692649714136234341314362641248598788071982344151914123922807220637798071510146483556194979595575729297274035652989680481805385685153280 657877903724043590101763021454154414548206265587020326387308463664583257333979989669944866434335490377427927449797758042851247712428447210951009481259560606938732490718539886409706689 264826257869842200176436862142518268437621337827421209879834215832436340476801218626325648956184840636374215443221111969993213164564287968498563131182033873575118286460108974805585133 s119566.down (by decide) (by decide +kernel) (by decide)⟩

private def s120330 : PLift (exactAt 120330 = (11328,645605435)) :=
  ⟨wheelJump (n:=119948) 382 6421829405227857303124622711356801835504238864697046647132886112548110573247845184981573884494695329973448588577220258391538327395540036622294181337598062152137125638302467482937455694819892873479707297120262 424383872924272633213027068827442517097781745811128266612736112225766916284864342539834237690925420633469034052564699294298079216315227853701255460327161638417872659079 89129754548721191603547668087071169774688249792104632914906635519902290133772893456497036607090190360699835442000930837629467095065293298973089790815398104494917109564 s119948.down (by decide) (by decide +kernel) (by decide)⟩

private def s120712 : PLift (exactAt 120712 = (11359,649341994)) :=
  ⟨wheelJump (n:=120330) 382 45251291320785394631167611685633416582122941365348650589785436766147444023355683519340774117543799992530622139104446723524552153309452835737389157018426570815556673091213420270092145083077756715842616690176 32689518399941116366066261349235485641691853437548700965452984669018084648052702099254934517082944337169562120509150143138748209791472902853554257943876878229 31523671977159467700694578814270480019547845646284477029178938677251627094499819474423296830564804779927146588542083143108363437664568946587878007879942973219 s120330.down (by decide) (by decide +kernel) (by decide)⟩

private def s121094 : PLift (exactAt 121094 = (11399,654177958)) :=
  ⟨wheelJump (n:=120712) 382 10318852573997744305106802825163712646506077665094825127033760352915693969460675993402938779656403357111803740667332383394655760585266170716755328463040117211166650497984605667290563198273669373523409927937536 198114384538892647549195394179145689719487003590628577727822224542877857892292253725863519673231115462517161992635710188503458644532937964706800429304089825877736002179634293847017095089283222698207467997 57884070144470321418891840877920855941655478869006084390413899832858074680657662423275909277360977683310509540860380192279905806225540436850972673053579190886645903034788053179018278424846057226400437427 s120712.down (by decide) (by decide +kernel) (by decide)⟩

private def s121476 : PLift (exactAt 121476 = (11432,658181029)) :=
  ⟨wheelJump (n:=121094) 382 55298596305720623432506190379192289103516823747249100740007553015850401296316169602806573609101359625050117873865853631805652230914573261349400119998525311264384696607713940302643038697501609936322183365929 586156677070321599215186125072796940477674339439323425636295943779130988459676191199749571579045454738698286032664339638439877066222135923076614323827821082170557849047 422010772481557090274501468459898401709146414774793010389779751791826373268024364186048637765024475192349795552174289428882949696097306340169806040644539196552815962702 s121094.down (by decide) (by decide +kernel) (by decide)⟩

private def s121858 : PLift (exactAt 121858 = (11462,661830025)) :=
  ⟨wheelJump (n:=121476) 382 6421419811470446182041224522335011119298992566615233588007609999732334688541681767500897347747038950235351000027164929283251421817818281788578789271582119847212494716199865127313062468877140941786525979643557 356089629834665098692525346137061326429739270773676168618497581586197884303353206513201861658306472753926165918232374594179278539534586299827388861274783 346781868264140475212922199365050207181719822360721345492761102450419980699796626839913522895808817946706339347550433140491842872764298216015442951775397 s121476.down (by decide) (by decide +kernel) (by decide)⟩

private def s122240 : PLift (exactAt 122240 = (11499,666345890)) :=
  ⟨wheelJump (n:=121858) 382 2133152818634636817614226767596087610484058155055637351022255693942069169170113712437536903733163607775842566068730399010824392340267797311408768160473682405048630007723925217868181269897349368560049230457081716 159200826968505245413117947141681834792189399110696732686950106812588391804379061139493820558764550015291468436875878162590671491159305653198397494758214174843226450260267772645544954477849 148067768182878211789567861381999526137923731348728941712826187737313544744353769663407125558691407617501362305975494510140448990270834382407893283256661027771838498055986247878525816103059 s121858.down (by decide) (by decide +kernel) (by decide)⟩

private def s122622 : PLift (exactAt 122622 = (11534,670631137)) :=
  ⟨wheelJump (n:=122240) 382 10298785217056257624330700929061125594353956722260174763634835159077820869276413244027890318136708468557651068893997674663764084633709044185708977439591212969688789193261189965450044613860999516927868547372293 11933485982184316597082840644593537112553031066573459120998616999210250267120415980662981053098607584008103972799557415122551656836821376299325473884035865541779453783686699495681 3327073764020737115130838092855488373299769934395160519967846691589764338026660107173372404733245326865900480633308213583691794497823454570270537140571419550237666735721165481400 s122240.down (by decide) (by decide +kernel) (by decide)⟩

private def s122744 : PLift (exactAt 122744 = (11542,671612701)) :=
  ⟨wheelJump (n:=122622) 122 110973077747014969921876927437282211833186926841614553447811607 51360463856650521350521771375914549820069 8396739439866777415968480137444498114457 s122622.down (by decide) (by decide +kernel) (by decide)⟩

private def s123004 : PLift (exactAt 123004 = (11564,674315957)) :=
  ⟨wheelJump (n:=122744) 260 4284027290286241976047784275829939992499494652877846773744135186414709200622797673065283102959465896708222635694106264118283683049074853185 9294313342495185319909763755735102375781936623200213573222846399114472884142797329318881528919168036504914519123 8096727135849137260801213999874580487421360594115208686648460979897302514820283212343356016494496072525786992496 s122744.down (by decide) (by decide +kernel) (by decide)⟩

private def s123386 : PLift (exactAt 123386 = (11593,677888560)) :=
  ⟨wheelJump (n:=123004) 382 1972550967140383028012787529447597581555406292722058856358021399547694113347683115943744424800087923962519453135086432727524049153222909422205982741215156417549206592302689294972047342907867224339594751112119552 4236533876872802340508385055147839791829813265082334319922207861057894040391604280348522686863936299800104323079665321723951618114430060770412334547 1944716813479159903851472788619354865825242511042587166794066380756716817239211835961725598415847967061936036586564374302655732005479546578074699777 s123004.down (by decide) (by decide +kernel) (by decide)⟩

private def s123768 : PLift (exactAt 123768 = (11631,682584264)) :=
  ⟨wheelJump (n:=123386) 382 14151425585441776947292448288097163914364145246790944022878541197964714603978131866382131282442208624053486746189735473332389658331859857863582921169406818033161525758541850025609361376330884905105680333013073 31105964631539312628745823204036108278743415994583428098261693833910572097339595309021473295499866826265237846957298712421998008206615813202645138219358036847382354217963368944295966311594228831 28710734904017663232345043814103989926349460932428237291919914048551850963363842258476148188553595201451632232354028646111646544986073204775954712708905524268741868391973620231508414350351493643 s123386.down (by decide) (by decide +kernel) (by decide)⟩

private def s124150 : PLift (exactAt 124150 = (11661,686303064)) :=
  ⟨wheelJump (n:=123768) 382 105345601673092771199949061404395383865429558945710483239803251354949648869283878811999491606962296758606835847456197908484754723401280488598339196624719463840610046804058202990749579043904035830125103941150 628697147546994987076150332078382410299259131195521794561362633876567103157690391761731093028144966813824373884956183900406819847942222063552869050228599 399876807391871563637216891832451692105981574876791639360844679150471799016476276273891346197967988510253884094690857598995991474352814766017889980602999 s123768.down (by decide) (by decide +kernel) (by decide)⟩

private def s124532 : PLift (exactAt 124532 = (11695,690530478)) :=
  ⟨wheelJump (n:=124150) 382 1644389819482401754919995575115656574472945328574549387927155753510118400236553104715438397233221918664121855634361747019320343427956547840681098556929669514160800475389330710460020003702436856990658597692440584 164533232652897551799975981757453007362482779549850814575243698079098148936006939403795551376601214530519027942839624801452008132003710526535742338662841986847458725116276661 19525403078363435582166244000128299974394253362696001966342704093060205365112635571486966228443802897190470402493460655606566131776049087845856631412652125679766868857685542 s124150.down (by decide) (by decide +kernel) (by decide)⟩

private def s124914 : PLift (exactAt 124914 = (11728,694646477)) :=
  ⟨wheelJump (n:=124532) 382 14126342604116434024939637175857133709058504465875657360050296560178747535709778315443490263597124255955623061513981018929760166516381801467482267699429387980454557636983258707704241116263517886997449098526720 1467974980147253381359855645619012537711265993832173171424209761334706132606648107868363430329610703799599307265206485754498856681278849191007963561179623247261428202419 1014389851546047177081570470506954978132253216523449807798491083892662052339747504949120094367592537360080936919426664852857842725010958396128139997121182494444807842556 s124532.down (by decide) (by decide +kernel) (by decide)⟩

private def s125296 : PLift (exactAt 125296 = (11759,698525040)) :=
  ⟨wheelJump (n:=124914) 382 872863894422068980382267776304219341012255178016553847409846046075266180182345730209809732642827354077734388671312745289805213437156317620322139772358371379107669350911893378664682568946376837487908215921152 103891333402956277166627739404287680474294704447487383380190074590132300667991904656838256729660013642858474536320678596126794705660423309543397811180401696429 101550141130168083410613708384714566200799431552896654134846579287168722197862999988222490611201822881464527559673050707219983696875007984913059247989773994231 s124914.down (by decide) (by decide +kernel) (by decide)⟩

private def s125678 : PLift (exactAt 125678 = (11791,702540580)) :=
  ⟨wheelJump (n:=125296) 382 17753089095977758130549378288260664920233734410632855507941533029575142119535424908160390783073319924678154638227943965351546356435588140903980834440053240204622094769393803112046627304653777193233460954182713397 14288976676548658379595192049894524306288860126753459788182018851203986093875982031577186010033933338344651658233895073648920595903321334617753858450742673332976693 7680972055492678187619772432177863912547595487687614493358732070561973439232601468340774795055467266330876039327513362440054753807812820188205876006408811202288090 s125296.down (by decide) (by decide +kernel) (by decide)⟩

private def s126060 : PLift (exactAt 126060 = (11827,707071878)) :=
  ⟨wheelJump (n:=125678) 382 6066623933230228920756571482600762729841436918784287756762511362387828295096549178652137709247380118176630799869865712171392241508033757520984304771888821733847653976183699110041766205783594664235341034867916808 3954733454297083240270777817526408776444773676912336643781899265796510436370314859163698421744857061034946275445165965246234218222567011931167761626675575499538096441948265902703704827 2995393077704155045359247217508426142544372346695565988257800486826364549188630097734593940599414093590754806704585081089143408332261319620652970383786187144212229796151564036253889691 s125678.down (by decide) (by decide +kernel) (by decide)⟩

private def s126442 : PLift (exactAt 126442 = (11856,710732939)) :=
  ⟨wheelJump (n:=126060) 382 145261532005438275884750977292881664456066236694058834269445350450291049809525515661028617711182583722499171882699969748706052770410561153042836815908336835114890342761478019689786886757060019195538797790298118 8611045090469883332337023390814334316969530896711783248519930186469454874085252876444591314059336381591211603852467679414304734791700730784658191249 4592284850436375194690076527609297502199750031128813400136470843346615954465539496113975897432712141582687469463246537390644238187589502250309819065 s126060.down (by decide) (by decide +kernel) (by decide)⟩

private def s126824 : PLift (exactAt 126824 = (11889,714911310)) :=
  ⟨wheelJump (n:=126442) 382 19335487506245788498736903599997748108793451170446171626724227549708751729151448803935898782785399244081129272301058015372842280588022922175776480834975668352808521366991701662326484683999253834225512998113024 2411377844708096129479799684189971501646010330602206295825826222804101418584421596923901708750995191603432640472171102650988296552973877641270012851852527622597929526763 1923720548110846176274431508113979011369787667821162113773517217493466129030992983743033879185049062917062764009653552201120723224434672300155212827672131949376102648420 s126442.down (by decide) (by decide +kernel) (by decide)⟩

private def s127206 : PLift (exactAt 127206 = (11914,718086507)) :=
  ⟨wheelJump (n:=126824) 382 329107363647546340949301932363789498085467635013748499786462724311208894289295401322816141340620290370523240256312699752240556769998424874563474818905197740405295280595964975936317399954843346021733661415936 39424167733515609810921962830071420138853509078455144653817374401114154393991453291716460137428669291096458109764136519501620833 22261953679603560958471104864589968341986756966901857446476995928085989351751589201418366499092203020434637581263784001490769129 s126824.down (by decide) (by decide +kernel) (by decide)⟩

private def s127588 : PLift (exactAt 127588 = (11946,722162479)) :=
  ⟨wheelJump (n:=127206) 382 282803808999522425737401168928017434878370959355920246420730472047103548201568605415973008743505570581957743940078929982896573549512369637780638498887105805457763485760615826920698874768637136620403071912704 23045868873456530297317808632909414204239671090031942245795960115728501957560383322439347729960839151527545994610533946776721764861101966882159647890594510981108269 3719312040456365830598521843153055171543342812035933990273700293030825233956039494799611954883620212353966965234741278532987489818801238334225221250230558078091077 s127206.down (by decide) (by decide +kernel) (by decide)⟩

private def s127970 : PLift (exactAt 127970 = (11984,727016947)) :=
  ⟨wheelJump (n:=127588) 382 11841829111908123642857231871675646622696561154013977346154652765661920618124907350024328749780219223065040625483527607749259175332199759515966387702271889647296948406864243555282797299514114953489241284825579520 110052581135097025162853858434414443166910679389667045399660163295490463550052451589810584498384544436656022511286617013385195918780891067831393086617097377150980931369320301720709478923707391179 86626026025577163621142400399337263523406002885171947865705927883975690153861503161125099025232935982453084628181283824574790846482644818702786721786134795419828376151053610184587573722442884329 s127588.down (by decide) (by decide +kernel) (by decide)⟩

private def s128352 : PLift (exactAt 128352 = (12017,731247072)) :=
  ⟨wheelJump (n:=127970) 382 2497151605294138807582115517933583076066362377231809804604137756281066924344193391431582301881623447697310555361937379391907179300751997306007676658515936421597786955025079127075595542209888352534528 3619844187766490004874702705542388928002858219367945878199018319128374519637161323650878026319299875483842255671754349564067479715150941140361294283131630227658211115957 2728801414407821790736215180303720459701086465190197520686900452954062928138607640170451010306620195294081640860820134728539973393621756791441115507982833069466622654638 s127970.down (by decide) (by decide +kernel) (by decide)⟩

private def s128734 : PLift (exactAt 128734 = (12051,735617294)) :=
  ⟨wheelJump (n:=128352) 382 14398170771420199411812966763866077937417710866853024032835472777090043795046641391784490415217599583125995152789740321685094025597975325459634169583571580870588240864501514838462094127182667526966177553913618 509132768780629899329943888311785515008196023511797422742249142478520901681087136694547836177623769600787333137312251476389791190736701867769201020529926772418820072964792001 83986805446261670032609656330689133335613992136175910606393731608503413397267426016302487487985624954774758878541257951908195709657531410822184173026744322395321993548630085 s128352.down (by decide) (by decide +kernel) (by decide)⟩

private def s129116 : PLift (exactAt 129116 = (12086,740129985)) :=
  ⟨wheelJump (n:=128734) 382 100427567235728633302973422643962670226743316075164834948254241574568002401801226935272370611495553930562621763578184492261544893548633010604928957644335365741331799489620375568070288502330381846275522825992 72922130718198653357463723336723030607785356055237724948209386749190064304946472866403442486639164849861918726656846920240112682436024565625152729054882510109797284756774342070977 47632942732310185660242152281332212695568676654213281241885861350282868243217821339790772334246234701523800268237239544589996869694171870913731672213670369749183704153574341937476 s128734.down (by decide) (by decide +kernel) (by decide)⟩

private def s129498 : PLift (exactAt 129498 = (12119,744397340)) :=
  ⟨wheelJump (n:=129116) 382 294322003012055737658320135293017103768840851815869561688804326836584279565723579224365659934492533262135787014942240616932573137730626030627891599602859350893590450653732256279440484726670698210710781952 4833635131852090275175258063097370778464260727840073925024372290056164641201097595892367593347212132338499125254206721842072247286483023486129884697206509106354857790627 3692606949134452694468935198865001799659532781940041944898581975909734823756448039702790249931210289412325491359599456035703532921246136565571722263634110993442804730379 s129116.down (by decide) (by decide +kernel) (by decide)⟩

private def s129582 : PLift (exactAt 129582 = (12128,745563127)) :=
  ⟨wheelJump (n:=129498) 84 524389790485440547827457616372676996105472 10265739180366733557108463555530786231825834791 988189809946997668879095680418884576480591620 s129498.down (by decide) (by decide +kernel) (by decide)⟩

private def s129880 : PLift (exactAt 129880 = (12149,748286942)) :=
  ⟨wheelJump (n:=129582) 298 1151116931967477917061671233215279122845397927469087183745438082954042009167170251787717144279383877730353080272946877996488963543719745651113090872027832647680050 235571492009851017867774674091857459497256609340880675148173504683359300695111315476505167035180662143149011 58507710887271936397145978491993239655860399411978732558679692611889502207926885081602812463635543622632267 s129582.down (by decide) (by decide +kernel) (by decide)⟩

private def s130262 : PLift (exactAt 130262 = (12183,752709452)) :=
  ⟨wheelJump (n:=129880) 382 31450833263995592868267119622189105744727889978153457445365034647726896295303803778121856140333917359711133777298337138810580984581017895544832785885876176040391850405601416707741946335324868980370426562059 762870644987013716942590560819067760980710019349617617194151290730193163094217725197555393083834888879873909788789823804676197155493468359771540920902839302064167994894122933 413556265991857112985407133985118747100529293998272741156924563866547746299244038378572279271301213087832154202208798873470477327624212368997836055501049986746060617698791374 s129880.down (by decide) (by decide +kernel) (by decide)⟩

private def s130644 : PLift (exactAt 130644 = (12219,757406156)) :=
  ⟨wheelJump (n:=130262) 382 117573199457652058538785918434120965050320728346702747181284336995029933829892451301700959384242803002987767697285001545497089626180573556510948971741184099782816085549717121887859620114298723994716932096 14376699437793335892485663039689748682471756800917366150425502625285136804581250244414984566011073222123570271096830211122196020876933899256169159383545085402998476537993603656677148457 8095391950174978199944310804079647404175934480947602807431094990041119533614650513655101040724360203500282827372349920070279881036340206921518373400085272863620675702310671158617214017 s130262.down (by decide) (by decide +kernel) (by decide)⟩

private def s131026 : PLift (exactAt 131026 = (12247,761069458)) :=
  ⟨wheelJump (n:=130644) 382 25435002305466589158959199193412663146157126667959293070543306008723629969026586832684983603786509530712385982353832107262398018003139619553916857394820090014503040511378360172981595561770230423306662576128 185355794459260970636064599149992374258946521014913732798481865758010394754129783622301658748195947665154083831704600730688830864194859365796779 149135918144937723488534446580661286972599376522168008186605807899539349404224608901764190164272880486088674511181480307933736709780979271405277 s130644.down (by decide) (by decide +kernel) (by decide)⟩

private def s131408 : PLift (exactAt 131408 = (12275,764743558)) :=
  ⟨wheelJump (n:=131026) 382 212146161988190063555965554077219794310793348782509044781276005855760339703267081977678971608349226874227648023977153823501991094890053108006563441551830293952614783634751239937807588752135793772767337219198214 201279035070324636694219507761076220977971907646627952904633325561931955516399419511490977638819576610178425324417607422018616830886504888527261 171265528855592964723210904347395407878275454628790354550243508477348803366991353584733648570463971014185262619516415167797687489183032373731561 s131026.down (by decide) (by decide +kernel) (by decide)⟩

private def s131790 : PLift (exactAt 131790 = (12311,769481338)) :=
  ⟨wheelJump (n:=131408) 382 11941037416795801130563185806396891999268718039017588964211363395301183735756626036691666194049033515396069108713757986560026159174163595233978158600157163065504981856840960399056265953572110588811150592 19669780872669750619074434417180567294936234017191192689464606730147234272004319525816323751800105335555298425990576818328870288727679742550083755799666093977626388923476956330585757057 10143860033572630008560581447759331832018943081386571820797245849381203224486992957726871590720157438567182630778520759751990626296273758245781908233988746869005026205028869785326079117 s131408.down (by decide) (by decide +kernel) (by decide)⟩

private def s132172 : PLift (exactAt 132172 = (12340,773308913)) :=
  ⟨wheelJump (n:=131790) 382 95739072510763921021254116200489825083345878629588422430537783802533699353598534709972068582737712579357816587111410815366867862254969117487832461484179361227853592583894843238524449988142407042681289669345285 31278176439504121495262971255487601614120828151897141053398953178270979868433236052730151083670672701945210121768524290661234703435697920578716594603 2543491997862898993837141560159961786575211458153278892450213290721174395941918381533628265975157280241269283535868931264448774914368666584517532970 s131790.down (by decide) (by decide +kernel) (by decide)⟩

private def s132554 : PLift (exactAt 132554 = (12374,777809705)) :=
  ⟨wheelJump (n:=132172) 382 6627822604848339436106846949017044154439218602340540245116007137952667427647637264927802014044084086777806239727327315571541568133846377082710584130839870933798940223761754667107375183881859339676436208413917440 1385273812262137080988994758611921528149582017713628989389583356139624141784948179533429719971863808116483941682683772064436987693175555634324771321946056371006743328135682547 814143946529020258599228207453014850193290545864830240386100031398091681282867120439522047710289341363413703410323812797346287856556450458961035761618567308476085014690456715 s132172.down (by decide) (by decide +kernel) (by decide)⟩

private def s132936 : PLift (exactAt 132936 = (12407,782190120)) :=
  ⟨wheelJump (n:=132554) 382 767520145693744401936586542982064043331965133303644734486491959883292495731497929356198415850061254066508854616932858149310261468606275373071222189871217226458190894622375432167803581399674805923973634001187 11456171794166266439539165408449714773707938232431644953547394618583126157082528232336603332801312926543663952792797956757268026494225040672331295650098569566883647015103 2577844397702666150054697407214377530756667977124653812451191618628449957180288415611944397495916455141585189283257807012695749557824848770646271952239785182021746230851 s132554.down (by decide) (by decide +kernel) (by decide)⟩

private def s133318 : PLift (exactAt 133318 = (12441,786716200)) :=
  ⟨wheelJump (n:=132936) 382 18005120576006504777458992873207089016104407253231101316913782023700325947058182049413141629154313805037127954277265786195927019394984697209781034151069288424386611915275760165968190862222978917876185880856850 1675974035670152325195727612199352728901493467250294449527915161033344693455692980228321660057483605663714828413963283652612862758439715777194563846545953290561850040400586783 486841948887523547187563810456553386814299818796451056276537962244840939287260127631864335485527863153042733965591880933324835648471114715184735931894534068924401517694902809 s132936.down (by decide) (by decide +kernel) (by decide)⟩

private def s133700 : PLift (exactAt 133700 = (12473,790988204)) :=
  ⟨wheelJump (n:=133318) 382 3616343845198516607073931573421172113751399127965329430282312291161061221566860496852539101445852738547194220347554758681337847297567633174783893456741995678961573739050695985421307952363975262843702499558293504 103611443111669702079689904903925422062735847561644635170022513931143944372178761711696625881539136781453446275703286490876877558744028234023670505994778534680428401 58251207079396333162975268960184041151472463588120325482433083430744810281252345812615293605597773303787536592998853169343344448540852961115073190267436481823582084 s133318.down (by decide) (by decide +kernel) (by decide)⟩

private def s134082 : PLift (exactAt 134082 = (12503,795005188)) :=
  ⟨wheelJump (n:=133700) 382 120558456555342758336116439879028696769919427732046207072637801825731562945616826537242671827873861460593558398998778209050423704473804593614468837325840945629253940649764665034716945155739352513011253257 6358577998394086853924400488200808082572199128354214611160311009283100278370008054881740482692040719596561778971558291631053665718448822624969276301176923 3916455349828456881898078983598658790563484312244858153752429638374657431354284721948344004595922891328454498207362116008347423571279466240482694732880296 s133700.down (by decide) (by decide +kernel) (by decide)⟩

private def s134464 : PLift (exactAt 134464 = (12537,799570460)) :=
  ⟨wheelJump (n:=134082) 382 6911659024232007684513385418753639938984302122588344379356648194358561084643355719415590295185843560038781124066446268403750001410479155291702537324020191255979007803352205969939595743332084017166461692226306057 2246875021109869398865170308079772146367605473545116095386830094881055749226277343113166448656767375134629147354041770392149057315231588082796473808219876307340621932023681423 69308607951915212624734105592989792766368965262371686090872209968007697565871138389792774049062383319637660789820697224319427309391141981794492449347546492232955121232601215 s134082.down (by decide) (by decide +kernel) (by decide)⟩

private def s134846 : PLift (exactAt 134846 = (12563,803071530)) :=
  ⟨wheelJump (n:=134464) 382 11557919943513987870467356350099631991098245647828569556243254121321056066229429352479835834937008996860092071223582335966593821088846975707083964800454140185779582333208636368691798220525778898947622721945623 22903928168724336428631574181200460720811878764802087758958210952511628868833954662069769296181995263698411531942198200616964545000717 4948627257804487122852797151914089314692020625398203039004256714183713592138728572291111157552916358108964806845744119627767679837657 s134464.down (by decide) (by decide +kernel) (by decide)⟩

private def s135228 : PLift (exactAt 135228 = (12596,807527697)) :=
  ⟨wheelJump (n:=134846) 382 4609040193738668450232190886218051556945089361445536276188534464721447283322255959215248435698336832360601394012145190862968529101517572251257520792807348988960713473110253879943938856466528719012471573196046341 20172643680301114043664107673223933956153326651359452944111768830349596448534782018125055270626674630615829371570287034836380502111726042521284820675956313242424660654691 18017536873185312438942702169902024486651990327634940328168663864533063773877841567840028109001143157328580054866774391233533837400900492790180589744098347180855118728096 s134846.down (by decide) (by decide +kernel) (by decide)⟩

private def s135610 : PLift (exactAt 135610 = (12633,812538584)) :=
  ⟨wheelJump (n:=135228) 382 91249230072294296826590772189071129892189015025007124426218572272800478776159669775037772496053399085116775747215871745392498178445262852435837420346122916602146466684233264949551945243886093959 7470873173136988717449099976707858593862651898195579012758329934508422519505782111961439243435073091939030151349820734181860941408103610112720162593112094840360270663282866975841950395237003 3206571274414441079015202128034695497851704802613913015212458442795316117388466206359002740349041010438996345446683170659450603281115503921690835246828816410570733849395257607181235587259877 s135228.down (by decide) (by decide +kernel) (by decide)⟩

private def s135992 : PLift (exactAt 135992 = (12665,816883570)) :=
  ⟨wheelJump (n:=135610) 382 39132534479349832679072517185774786726072707410523806341347083686689845085851075374127366165059260767987693433214548248742131134745326575309647672425865116881388992241874149997633834358871684312599672582872301568 178165717020142082772870391890293436739744365536077132064132979812269299646348050296311426910415488743195499048796279472291722012578874526967448614522481474100021367 100167222968422791213565612048934392934119281890503490987765504848235435453734963822138316867224167307445608381493090617164249871105672012728670904590215621217748979 s135610.down (by decide) (by decide +kernel) (by decide)⟩

private def s136374 : PLift (exactAt 136374 = (12699,821514474)) :=
  ⟨wheelJump (n:=135992) 382 19308341566729575638040483166406108006702946648944187278311726661933399243437840761815441562031669523456640951982580241877869596560375002675378718313808128921094668739745148069705056841191205145438987326494991 3650466411718559677968929299681620467587163154278053238457185579875776355098036051819710755006231583442744619368696001825393646893489232236920865406484834787344108175001018779 330410450466676484041028434963613376361702789396704817063844552017341100296076353029675228157936267077903544391574626533881987215649273840091464598694968528500110209726572959 s135992.down (by decide) (by decide +kernel) (by decide)⟩

private def s136756 : PLift (exactAt 136756 = (12739,826976748)) :=
  ⟨wheelJump (n:=136374) 382 117955924878670788429028574794873432995842857916748782770169790255014391669505613959420199034925237203831816735574682975435931481198092491925463452043413019973858527385550412059387731263497844698013765120 25854333682363242645159618845204849876132263687333556043630872902435266198439038908076496535489231422588996134033123196300235437640212452265920260580636068194696252158388773102246772942168153638090817809547 5027079476606643496007767004699401706827910530163376722055314691732014059861745056613386477186068213430297184491760958317775552063896430089544670873784785447148713474960409125322813945628249462742593283434 s136374.down (by decide) (by decide +kernel) (by decide)⟩

private def s137138 : PLift (exactAt 137138 = (12768,830948253)) :=
  ⟨wheelJump (n:=136756) 382 2351464006664152656770082890673031629854298288818981155034897727734628378142595578371456559426342422440580049027163065240199461689322422035763320207167674698587124655237191491432169163921455224171918263633 91233161742106153612084370091755884716723324084706686644219287198704758038317084569182473528141010275392819320954636504339557078590590440889978808969 69218471485161611530817115001952239972245594870346830416200805271140332377606453381312923136428520954054218479289394784075116373581210398650363563058 s136756.down (by decide) (by decide +kernel) (by decide)⟩

private def s137520 : PLift (exactAt 137520 = (12804,835892095)) :=
  ⟨wheelJump (n:=137138) 382 10770332869640089515818287479557347954362220377834155182019938511784495412487334968586342677053385271011039274875186633558172050866733081970233656249025927746525554989764486355308085365904288890136090978025486 91081382373886775327353015768299422680647132450618352515025798350983564287226905660097467655135476407710101099509180141805002069414736323357076677454945061030433990260105248362829236247 24750271915240612212706682209158323277961820993820195565243638905562075152968082342661641820202730963456897590114416354468536719013705902098491811524619336270803292934666116090552095808 s137138.down (by decide) (by decide +kernel) (by decide)⟩

private def s137902 : PLift (exactAt 137902 = (12831,839610336)) :=
  ⟨wheelJump (n:=137520) 382 23296542244239545959802620236636164487148990790793498115354151537197773114645342792765788500101547394860106814220953374101034515491282549197081922628164212511426459493160882110460174787446299015257025304659512 5653124688017406490993123343662828601189288487171134271903294966505871015665677498829414477901757282498478592664466351531075206107122990387 3210327116216363723674427986009683093754278564520739662878343304015608205728170936784187816660734417553727569514682645033541935706880332963 s137520.down (by decide) (by decide +kernel) (by decide)⟩

private def s138284 : PLift (exactAt 138284 = (12865,844305364)) :=
  ⟨wheelJump (n:=137902) 382 6551845612219434228203563789414566798240162624090877940474189462440683556536719083633558883929644229903869473206939814512287139050720007433065120733980474529198117493033803765489688877267351413427079498170487 5826535539796132184835873906852890773851690702347375063301254341746090609934138575091042295696894386156651218421137603894501069466851350240305717360779136972665342044069167847 83262124653060833611780537265371539639739867042434488081317259036461414278393076432511530804395101072346403872741857462177639388691904323824477863541317595819142510447939957 s137902.down (by decide) (by decide +kernel) (by decide)⟩

private def s138518 : PLift (exactAt 138518 = (12887,847350344)) :=
  ⟨wheelJump (n:=138284) 234 54307942754017978456857302428870495038046872177596662444340190910914070609826722635851668994173143879620509409556905066526 127513943861632733403717805962006046305073597482351892849881183577179243376168238586521586558896224813675166767751 113223167591504746214575482747248554946735145564002510781739157341796164841071085968764374764240679949434803044504 s138284.down (by decide) (by decide +kernel) (by decide)⟩

private def s138666 : PLift (exactAt 138666 = (12902,849429329)) :=
  ⟨wheelJump (n:=138518) 148 18077135368594573686389506731397612912311554387427821984211435108332705203956003 133783095249859899450920129827611601902367750660758017644411213699224917177687 33842745519089027031471857066376331906013110711186908159951391923771129855222 s138518.down (by decide) (by decide +kernel) (by decide)⟩

private def s139048 : PLift (exactAt 139048 = (12928,853039561)) :=
  ⟨wheelJump (n:=138666) 382 10682544144266064261642053032428714731082036510350615303773333800413735809708496855389017191911491033849399643126154986472873479148113113823750786927705269086894155686910826256058648877850782478911304111359499 50886559637522102839768228656198553885076480184737488129937641561069691072412647847602185511332282151122933146838610312878688703681439 7071185387905203684088106510756718908628356195965858140744613828266025776965118006317040152387029013573661136869351129144440646574992 s138666.down (by decide) (by decide +kernel) (by decide)⟩

private def s139430 : PLift (exactAt 139430 = (12961,857635362)) :=
  ⟨wheelJump (n:=139048) 382 10849296330036260955674004598212431498742696619932763559469068923204936418430882598586326666310028757571201936660035497035992083430849204231549263115484594395604703143940743805124999935314422854278666742696248681 55841318189428696752744829790096779115936386049147654896910761278224589613641025523171020985342848284999461208379166022084848419907585770283096936098902497553818724415157 31880029115078710740783668710829112036694329204805128398316368821158640694820324917316899216259626890602916037406238183442170862513535226211163498615029070778211979717641 s139048.down (by decide) (by decide +kernel) (by decide)⟩

private def s139812 : PLift (exactAt 139812 = (12992,861963629)) :=
  ⟨wheelJump (n:=139430) 382 2449443174904272104898795997660210191619852468067186344168819849689512952708016891455881041329242660493275493105857837773537530323189914119634484497992169375271395850671521066919497988982597964501931657472 3115436043495353555664154186834266295940930691030545221993739185172573724675535129387580102714005386997313813471817646323603440316486872063419292401750703673109 474124051812589413366315308006703782209989555619313057849944893825430545617421879869457384185803283958605692297445497426360401365675969291521384464145494333533 s139430.down (by decide) (by decide +kernel) (by decide)⟩

private def s140194 : PLift (exactAt 140194 = (13023,866303622)) :=
  ⟨wheelJump (n:=139812) 382 65524955317822814638652717324917339998640877139164669125471446365761055712019340427102847385913428759396581605993108521983224424576338752402526440639400970377878809911146049211952037186523841865482578583882496 3387996554045972824168255745671584935714724758221058238098574467759507546690093680561361523973315011791198762273168334588820175227390581161721185089747066584167 2630040886455639152685077819989885608277328356366864516941275179954693851988270848407849374493477510374129418404541885723970007134108630771999469403442653161488 s139812.down (by decide) (by decide +kernel) (by decide)⟩

private def s140576 : PLift (exactAt 140576 = (13057,871076486)) :=
  ⟨wheelJump (n:=140194) 382 2636562831480856560490184080702108243372756688986029182727900426589758857045317864031206673537084478510742208176776516941704950623251421724536040290357647250000708446571825802614070701758913142795097187685501184 10190616598143753716039540541510514392777942473077569410636644874489352355781244616256914022355445522883998124317421779153489321670828170535175549817182084468548848761411122743 912246943164183591076348988514174525367047388370142891115028597335863089930655321216423462782006753021634410977502209104869085304303369577226339946976674532857993814275437617 s140194.down (by decide) (by decide +kernel) (by decide)⟩

private def s140958 : PLift (exactAt 140958 = (13094,876284435)) :=
  ⟨wheelJump (n:=140576) 382 4961059941310374918523388819782383818860695232826315522952798145646413418887697456326753502716462058693596256863047744913247322370959642444827022256853740201176065631760346254461185858114639562304920633343279232 31131522678824916403275507670446449316584797528106622045452323875426124517440770729454893154942922969140246266948011320112607312404427481326025671980059322503967402210883811486677471931855469 18376017343091739869006386952167997478560582934175360770642113615972486927714851857477168493626677570552805477122816903879604481495813610089492649011021636126876677745058139497884917961906510 s140576.down (by decide) (by decide +kernel) (by decide)⟩

private def s141340 : PLift (exactAt 141340 = (13126,880801779)) :=
  ⟨wheelJump (n:=140958) 382 765373978648709802610295620109889321878778572812669372383678501635152312585785942353574085575791247602345740372318237674851957700411282686406204355942881194864230398418554882488052630315548796849533881892 618668800247225263714774025152652094115858676909077675529664256261827235202457147381787833339731346796609789096718221883975018329023084363774488089578381392405321629 364492970236219676073704545812309296405548486696879659952461228867191774810804074142821525001198720337596997239751149903155004333963775619233584481738977240578116220 s140958.down (by decide) (by decide +kernel) (by decide)⟩

private def s141722 : PLift (exactAt 141722 = (13161,885756360)) :=
  ⟨wheelJump (n:=141340) 382 757465990888140731243685119011940322199683633964536888251490897637523678204349716596064867705323652840405251942925516845034638571110090427247031355832714389809115518167820959087133479118525243953559938999684271113 1918033818468417365582234315876329379225693200619501071681054522247769754439104869890590179569538877292748803048518178849140501790332313774971401876015059643357484583872296822342563 854301110300640074044057660207192765746524297405724885144849457224727889619631067789368329770463645947687605430455660648694236760833173696072086623027762689822687627407851405158224 s141340.down (by decide) (by decide +kernel) (by decide)⟩

private def s142104 : PLift (exactAt 142104 = (13194,890439709)) :=
  ⟨wheelJump (n:=141722) 382 7705282941934582702447693604197172476547600378470307991211678268825937361072303148948338814693472296249552958663510037485509927917299357839153772763353778822380580087730751159487291130008607110947526461030519 104088065596382395640708542030932098492280456349503184386913879621884955481964941896104472634160754191482853668021326249665925242132833046724983299596941492915622275107801 9289955573832056555181300155208746543812678807715324340632710202395508111642093062200667953606664805539090818015015642791866906611323149036851430337401682709963405548516 s141722.down (by decide) (by decide +kernel) (by decide)⟩

private def s142486 : PLift (exactAt 142486 = (13222,894423581)) :=
  ⟨wheelJump (n:=142104) 382 6466369221972501997159868827466980237291818135746901587969346189238711431617731088089218518782147437284777756495095591988862216390744297133372749031083434833806850040606709356547523965154749487613640258027525 1941431253903229931031770118941934016909918073920558957132476866377566140103227157102678759393438467791210612085077349599047919656784052427243761 216366855601896834542233401144375470845041000666151784964850816092316268490330751632067655259545343692479267276473793921852876635268885868349214 s142104.down (by decide) (by decide +kernel) (by decide)⟩

private def s142868 : PLift (exactAt 142868 = (13253,898846294)) :=
  ⟨wheelJump (n:=142486) 382 12491200310536934478288219262792231745010153419666738413867381324259611166705673698787759733953924164175545978142678529520933986127100850518969907925701675222144121617077659021306052512889659182645723550592018 6083242056911690899631115130549237933543827136751012128140738376376883740930356619860120727541682647816107833639837151644229970691450010157736233433152916541743 137100993515123408296380280761777541021287760317380730371913379397344650019946946304788898914890340123070920393565928116028270129132823032389250082069052410094 s142486.down (by decide) (by decide +kernel) (by decide)⟩

private def s143250 : PLift (exactAt 143250 = (13280,902708573)) :=
  ⟨wheelJump (n:=142868) 382 8655875800699567667546289107917221730625587255113595914420624166860701523120984410674815189922686782391639752082022254776703948418011413663517587086998473336058602327688588505259944289083960587299651584 15774396042389192083549210977788042449849657361378582013607558520926762253511330974155733259915402605974761852915563402067653491036917392069 1956228206520402653694516945407410531778533075589567375578601521335591913854699735222095494566105957021856916055643029128595923312848332689 s142868.down (by decide) (by decide +kernel) (by decide)⟩

private def s143632 : PLift (exactAt 143632 = (13314,907585989)) :=
  ⟨wheelJump (n:=143250) 382 6496487542190066674533946572609230625829359336245708513832646858171717526807653623772994991805367933940325110568676768255066898880387730846139130040715126662034964270958355558308853018762459004384293446221839 21289500041343050748533428307269859044188103371760530827796369298118726911035525877753720097337793969402473012943827715895999972124001353172740544598782152687381928446089541407 6668064500584624148114370129318162992116363951403187054451060152889074104585382270705142616078429192473875776870005211129421045238727442751300845485261382218144658444961900336 s143250.down (by decide) (by decide +kernel) (by decide)⟩

private def s144014 : PLift (exactAt 144014 = (13344,911900609)) :=
  ⟨wheelJump (n:=143632) 382 157147172484907461749618724126537456677383414170067368067586826114816775510914925932505371042900388068323600362895279978167925767402559371358749566897016321544194262772283613412169276757185617904132996471 54279405337335250886189708047878251036285807364175618653735701337731854454410322395426146378787158261314964824300429061806918797126971365998381954789493011 32065804083490085721241367442636301818548791668488538598014562350020233726948358681160303250365158524552005066174820919468534318385858650528223311448817456 s143632.down (by decide) (by decide +kernel) (by decide)⟩

private def s144396 : PLift (exactAt 144396 = (13372,915938635)) :=
  ⟨wheelJump (n:=144014) 382 7705290680146892111998026870772300023481934432187929500108390407879222530490188325044699243723606747816887232719357139148934824246102220467673563426688889138321169099547030024091226635835652565197650508717351 2833394857356374578686698431063968522360193232431058587675765257485741611273454210596804362129207970022851311998849934711359259351800879881737007 985042349694321318016895474572569690008804732004635657291986780955466643368797173531690333738399983711905652820659911837027204985730983274756360 s144014.down (by decide) (by decide +kernel) (by decide)⟩

private def s144778 : PLift (exactAt 144778 = (13405,920710042)) :=
  ⟨wheelJump (n:=144396) 382 44947626690418685367949221350747569141726424353292456940248065082358300041871859347849047956586520718031857558605721238889985098763917999065396866616627863599955323254722601653727800913743334078633998706303493 192472464784726286002625575017808268650477612368467319055236125226970681648598169612123489909660791226034102898341341848067739233070417871594685348579032748242440593949447 111998051266330601593423857986410863680477059828062684919558917644238455901181340778825637000918334164483992403499467233122264976206988520339113133301175685835093300600165 s144396.down (by decide) (by decide +kernel) (by decide)⟩

private def s145160 : PLift (exactAt 145160 = (13435,925059048)) :=
  ⟨wheelJump (n:=144778) 382 62149573660694587001649478495107254980337180598578250682618983326671506729884776531803129047947982398112578619189364070852226064330216308876412675913320354819750602093102054669115219751927885331457253765898313984 68874618825029187078684749349329901069584159620152997181010052818311231823596642769806472523869603065771895823407596438137609590259265362688124343391905913 21958597844581514352159620690208160210003137202751330719523352929960240593249904020638828087641654480786585501464541036518911869230376180498512239777300772 s144778.down (by decide) (by decide +kernel) (by decide)⟩

private def s145268 : PLift (exactAt 145268 = (13443,926220836)) :=
  ⟨wheelJump (n:=145160) 108 1340933636260788692369539495284663421702801150381021448 197831351384299273239227148583468164028421 29674314115702641668760113713230314691321 s145160.down (by decide) (by decide +kernel) (by decide)⟩

private def g0 : PLift (∀ j < 0, good j) := ⟨by omega⟩

private def g1 : PLift (∀ j < 1, good j) :=
  ⟨extend 0 g0.down (term (p:=2) (t:=6) s2.down s6.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g2 : PLift (∀ j < 2, good j) :=
  ⟨extend 1 g1.down (term (p:=3) (t:=30) s3.down s30.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g3 : PLift (∀ j < 3, good j) :=
  ⟨extend 2 g2.down (term (p:=5) (t:=6) s5.down s6.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g4 : PLift (∀ j < 4, good j) :=
  ⟨extend 3 g3.down (term (p:=7) (t:=12) s7.down s12.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g5 : PLift (∀ j < 5, good j) :=
  ⟨extend 4 g4.down (term (p:=11) (t:=20) s11.down s20.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g6 : PLift (∀ j < 6, good j) :=
  ⟨extend 5 g5.down (term (p:=13) (t:=228) s13.down s228.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g7 : PLift (∀ j < 7, good j) :=
  ⟨extend 6 g6.down (term (p:=17) (t:=42) s17.down s42.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g8 : PLift (∀ j < 8, good j) :=
  ⟨extend 7 g7.down (term (p:=19) (t:=84) s19.down s84.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g9 : PLift (∀ j < 9, good j) :=
  ⟨extend 8 g8.down (term (p:=23) (t:=84) s23.down s84.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g10 : PLift (∀ j < 10, good j) :=
  ⟨extend 9 g9.down (term (p:=29) (t:=18) s29.down s18.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g11 : PLift (∀ j < 11, good j) :=
  ⟨extend 10 g10.down (term (p:=31) (t:=168) s31.down s168.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g12 : PLift (∀ j < 12, good j) :=
  ⟨extend 11 g11.down (term (p:=37) (t:=110) s37.down s110.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g13 : PLift (∀ j < 13, good j) :=
  ⟨extend 12 g12.down (term (p:=41) (t:=48) s41.down s48.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g14 : PLift (∀ j < 14, good j) :=
  ⟨extend 13 g13.down (term (p:=43) (t:=30) s43.down s30.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g15 : PLift (∀ j < 15, good j) :=
  ⟨extend 14 g14.down (term (p:=47) (t:=168) s47.down s168.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g16 : PLift (∀ j < 16, good j) :=
  ⟨extend 15 g15.down (term (p:=53) (t:=98) s53.down s98.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g17 : PLift (∀ j < 17, good j) :=
  ⟨extend 16 g16.down (term (p:=59) (t:=114) s59.down s114.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g18 : PLift (∀ j < 18, good j) :=
  ⟨extend 17 g17.down (term (p:=61) (t:=878) s61.down s878.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g19 : PLift (∀ j < 19, good j) :=
  ⟨extend 18 g18.down (term (p:=67) (t:=164) s67.down s164.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g20 : PLift (∀ j < 20, good j) :=
  ⟨extend 19 g19.down (term (p:=71) (t:=68) s71.down s68.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g21 : PLift (∀ j < 21, good j) :=
  ⟨extend 20 g20.down (term (p:=73) (t:=798) s73.down s798.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g22 : PLift (∀ j < 22, good j) :=
  ⟨extend 21 g21.down (term (p:=79) (t:=104) s79.down s104.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g23 : PLift (∀ j < 23, good j) :=
  ⟨extend 22 g22.down (term (p:=83) (t:=1034) s83.down s1034.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g24 : PLift (∀ j < 24, good j) :=
  ⟨extend 23 g23.down (term (p:=89) (t:=74) s89.down s74.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g25 : PLift (∀ j < 25, good j) :=
  ⟨extend 24 g24.down (term (p:=97) (t:=1874) s97.down s1874.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g26 : PLift (∀ j < 26, good j) :=
  ⟨extend 25 g25.down (term (p:=101) (t:=2918) s101.down s2918.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g27 : PLift (∀ j < 27, good j) :=
  ⟨extend 26 g26.down (term (p:=103) (t:=1512) s103.down s1512.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g28 : PLift (∀ j < 28, good j) :=
  ⟨extend 27 g27.down (term (p:=107) (t:=90) s107.down s90.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g29 : PLift (∀ j < 29, good j) :=
  ⟨extend 28 g28.down (term (p:=109) (t:=492) s109.down s492.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g30 : PLift (∀ j < 30, good j) :=
  ⟨extend 29 g29.down (term (p:=113) (t:=80) s113.down s80.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g31 : PLift (∀ j < 31, good j) :=
  ⟨extend 30 g30.down (term (p:=127) (t:=54) s127.down s54.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g32 : PLift (∀ j < 32, good j) :=
  ⟨extend 31 g31.down (term (p:=131) (t:=1032) s131.down s1032.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g33 : PLift (∀ j < 33, good j) :=
  ⟨extend 32 g32.down (term (p:=137) (t:=6680) s137.down s6680.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g34 : PLift (∀ j < 34, good j) :=
  ⟨extend 33 g33.down (term (p:=139) (t:=1454) s139.down s1454.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g35 : PLift (∀ j < 35, good j) :=
  ⟨extend 34 g34.down (term (p:=149) (t:=824) s149.down s824.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g36 : PLift (∀ j < 36, good j) :=
  ⟨extend 35 g35.down (term (p:=151) (t:=810) s151.down s810.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g37 : PLift (∀ j < 37, good j) :=
  ⟨extend 36 g36.down (term (p:=157) (t:=1304) s157.down s1304.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g38 : PLift (∀ j < 38, good j) :=
  ⟨extend 37 g37.down (term (p:=163) (t:=7014) s163.down s7014.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g39 : PLift (∀ j < 39, good j) :=
  ⟨extend 38 g38.down (term (p:=167) (t:=62) s167.down s62.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g40 : PLift (∀ j < 40, good j) :=
  ⟨extend 39 g39.down (term (p:=173) (t:=758) s173.down s758.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g41 : PLift (∀ j < 41, good j) :=
  ⟨extend 40 g40.down (term (p:=179) (t:=824) s179.down s824.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g42 : PLift (∀ j < 42, good j) :=
  ⟨extend 41 g41.down (term (p:=181) (t:=2054) s181.down s2054.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g43 : PLift (∀ j < 43, good j) :=
  ⟨extend 42 g42.down (term (p:=191) (t:=350) s191.down s350.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g44 : PLift (∀ j < 44, good j) :=
  ⟨extend 43 g43.down (term (p:=193) (t:=272) s193.down s272.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g45 : PLift (∀ j < 45, good j) :=
  ⟨extend 44 g44.down (term (p:=197) (t:=1934) s197.down s1934.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g46 : PLift (∀ j < 46, good j) :=
  ⟨extend 45 g45.down (term (p:=199) (t:=3990) s199.down s3990.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g47 : PLift (∀ j < 47, good j) :=
  ⟨extend 46 g46.down (term (p:=211) (t:=1490) s211.down s1490.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g48 : PLift (∀ j < 48, good j) :=
  ⟨extend 47 g47.down (term (p:=223) (t:=1292) s223.down s1292.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g49 : PLift (∀ j < 49, good j) :=
  ⟨extend 48 g48.down (term (p:=227) (t:=1448) s227.down s1448.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g50 : PLift (∀ j < 50, good j) :=
  ⟨extend 49 g49.down (term (p:=229) (t:=270) s229.down s270.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g51 : PLift (∀ j < 51, good j) :=
  ⟨extend 50 g50.down (term (p:=233) (t:=1382) s233.down s1382.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g52 : PLift (∀ j < 52, good j) :=
  ⟨extend 51 g51.down (term (p:=239) (t:=1742) s239.down s1742.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g53 : PLift (∀ j < 53, good j) :=
  ⟨extend 52 g52.down (term (p:=241) (t:=1182) s241.down s1182.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g54 : PLift (∀ j < 54, good j) :=
  ⟨extend 53 g53.down (term (p:=251) (t:=3908) s251.down s3908.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g55 : PLift (∀ j < 55, good j) :=
  ⟨extend 54 g54.down (term (p:=257) (t:=830) s257.down s830.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g56 : PLift (∀ j < 56, good j) :=
  ⟨extend 55 g55.down (term (p:=263) (t:=5438) s263.down s5438.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g57 : PLift (∀ j < 57, good j) :=
  ⟨extend 56 g56.down (term (p:=269) (t:=642) s269.down s642.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g58 : PLift (∀ j < 58, good j) :=
  ⟨extend 57 g57.down (term (p:=271) (t:=1098) s271.down s1098.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g59 : PLift (∀ j < 59, good j) :=
  ⟨extend 58 g58.down (term (p:=277) (t:=464) s277.down s464.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g60 : PLift (∀ j < 60, good j) :=
  ⟨extend 59 g59.down (term (p:=281) (t:=354) s281.down s354.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g61 : PLift (∀ j < 61, good j) :=
  ⟨extend 60 g60.down (term (p:=283) (t:=998) s283.down s998.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g62 : PLift (∀ j < 62, good j) :=
  ⟨extend 61 g61.down (term (p:=293) (t:=3218) s293.down s3218.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g63 : PLift (∀ j < 63, good j) :=
  ⟨extend 62 g62.down (term (p:=307) (t:=284) s307.down s284.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g64 : PLift (∀ j < 64, good j) :=
  ⟨extend 63 g63.down (term (p:=311) (t:=3210) s311.down s3210.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g65 : PLift (∀ j < 65, good j) :=
  ⟨extend 64 g64.down (term (p:=313) (t:=1194) s313.down s1194.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g66 : PLift (∀ j < 66, good j) :=
  ⟨extend 65 g65.down (term (p:=317) (t:=212) s317.down s212.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g67 : PLift (∀ j < 67, good j) :=
  ⟨extend 66 g66.down (term (p:=331) (t:=294) s331.down s294.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g68 : PLift (∀ j < 68, good j) :=
  ⟨extend 67 g67.down (term (p:=337) (t:=810) s337.down s810.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g69 : PLift (∀ j < 69, good j) :=
  ⟨extend 68 g68.down (term (p:=347) (t:=4298) s347.down s4298.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g70 : PLift (∀ j < 70, good j) :=
  ⟨extend 69 g69.down (term (p:=349) (t:=3710) s349.down s3710.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g71 : PLift (∀ j < 71, good j) :=
  ⟨extend 70 g70.down (term (p:=353) (t:=4664) s353.down s4664.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g72 : PLift (∀ j < 72, good j) :=
  ⟨extend 71 g71.down (term (p:=359) (t:=1694) s359.down s1694.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g73 : PLift (∀ j < 73, good j) :=
  ⟨extend 72 g72.down (term (p:=367) (t:=2400) s367.down s2400.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g74 : PLift (∀ j < 74, good j) :=
  ⟨extend 73 g73.down (term (p:=373) (t:=462) s373.down s462.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g75 : PLift (∀ j < 75, good j) :=
  ⟨extend 74 g74.down (term (p:=379) (t:=332) s379.down s332.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g76 : PLift (∀ j < 76, good j) :=
  ⟨extend 75 g75.down (term (p:=383) (t:=182) s383.down s182.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g77 : PLift (∀ j < 77, good j) :=
  ⟨extend 76 g76.down (term (p:=389) (t:=8748) s389.down s8748.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g78 : PLift (∀ j < 78, good j) :=
  ⟨extend 77 g77.down (term (p:=397) (t:=384) s397.down s384.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g79 : PLift (∀ j < 79, good j) :=
  ⟨extend 78 g78.down (term (p:=401) (t:=6842) s401.down s6842.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g80 : PLift (∀ j < 80, good j) :=
  ⟨extend 79 g79.down (term (p:=409) (t:=1260) s409.down s1260.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g81 : PLift (∀ j < 81, good j) :=
  ⟨extend 80 g80.down (term (p:=419) (t:=9312) s419.down s9312.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g82 : PLift (∀ j < 82, good j) :=
  ⟨extend 81 g81.down (term (p:=421) (t:=440) s421.down s440.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g83 : PLift (∀ j < 83, good j) :=
  ⟨extend 82 g82.down (term (p:=431) (t:=6884) s431.down s6884.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g84 : PLift (∀ j < 84, good j) :=
  ⟨extend 83 g83.down (term (p:=433) (t:=1182) s433.down s1182.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g85 : PLift (∀ j < 85, good j) :=
  ⟨extend 84 g84.down (term (p:=439) (t:=1290) s439.down s1290.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g86 : PLift (∀ j < 86, good j) :=
  ⟨extend 85 g85.down (term (p:=443) (t:=702) s443.down s702.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g87 : PLift (∀ j < 87, good j) :=
  ⟨extend 86 g86.down (term (p:=449) (t:=572) s449.down s572.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g88 : PLift (∀ j < 88, good j) :=
  ⟨extend 87 g87.down (term (p:=457) (t:=108) s457.down s108.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g89 : PLift (∀ j < 89, good j) :=
  ⟨extend 88 g88.down (term (p:=461) (t:=1628) s461.down s1628.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g90 : PLift (∀ j < 90, good j) :=
  ⟨extend 89 g89.down (term (p:=463) (t:=3990) s463.down s3990.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g91 : PLift (∀ j < 91, good j) :=
  ⟨extend 90 g90.down (term (p:=467) (t:=7640) s467.down s7640.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g92 : PLift (∀ j < 92, good j) :=
  ⟨extend 91 g91.down (term (p:=479) (t:=348) s479.down s348.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g93 : PLift (∀ j < 93, good j) :=
  ⟨extend 92 g92.down (term (p:=487) (t:=7482) s487.down s7482.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g94 : PLift (∀ j < 94, good j) :=
  ⟨extend 93 g93.down (term (p:=491) (t:=5982) s491.down s5982.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g95 : PLift (∀ j < 95, good j) :=
  ⟨extend 94 g94.down (term (p:=499) (t:=432) s499.down s432.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g96 : PLift (∀ j < 96, good j) :=
  ⟨extend 95 g95.down (term (p:=503) (t:=10338) s503.down s10338.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g97 : PLift (∀ j < 97, good j) :=
  ⟨extend 96 g96.down (term (p:=509) (t:=12348) s509.down s12348.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g98 : PLift (∀ j < 98, good j) :=
  ⟨extend 97 g97.down (term (p:=521) (t:=1668) s521.down s1668.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g99 : PLift (∀ j < 99, good j) :=
  ⟨extend 98 g98.down (term (p:=523) (t:=1722) s523.down s1722.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g100 : PLift (∀ j < 100, good j) :=
  ⟨extend 99 g99.down (term (p:=541) (t:=1218) s541.down s1218.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g101 : PLift (∀ j < 101, good j) :=
  ⟨extend 100 g100.down (term (p:=547) (t:=8388) s547.down s8388.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g102 : PLift (∀ j < 102, good j) :=
  ⟨extend 101 g101.down (term (p:=557) (t:=1292) s557.down s1292.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g103 : PLift (∀ j < 103, good j) :=
  ⟨extend 102 g102.down (term (p:=563) (t:=10668) s563.down s10668.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g104 : PLift (∀ j < 104, good j) :=
  ⟨extend 103 g103.down (term (p:=569) (t:=150) s569.down s150.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g105 : PLift (∀ j < 105, good j) :=
  ⟨extend 104 g104.down (term (p:=571) (t:=1694) s571.down s1694.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g106 : PLift (∀ j < 106, good j) :=
  ⟨extend 105 g105.down (term (p:=577) (t:=13164) s577.down s13164.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g107 : PLift (∀ j < 107, good j) :=
  ⟨extend 106 g106.down (term (p:=587) (t:=1700) s587.down s1700.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g108 : PLift (∀ j < 108, good j) :=
  ⟨extend 107 g107.down (term (p:=593) (t:=1052) s593.down s1052.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g109 : PLift (∀ j < 109, good j) :=
  ⟨extend 108 g108.down (term (p:=599) (t:=3122) s599.down s3122.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g110 : PLift (∀ j < 110, good j) :=
  ⟨extend 109 g109.down (term (p:=601) (t:=4862) s601.down s4862.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g111 : PLift (∀ j < 111, good j) :=
  ⟨extend 110 g110.down (term (p:=607) (t:=4862) s607.down s4862.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g112 : PLift (∀ j < 112, good j) :=
  ⟨extend 111 g111.down (term (p:=613) (t:=308) s613.down s308.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g113 : PLift (∀ j < 113, good j) :=
  ⟨extend 112 g112.down (term (p:=617) (t:=132) s617.down s132.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g114 : PLift (∀ j < 114, good j) :=
  ⟨extend 113 g113.down (term (p:=619) (t:=3314) s619.down s3314.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g115 : PLift (∀ j < 115, good j) :=
  ⟨extend 114 g114.down (term (p:=631) (t:=1040) s631.down s1040.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g116 : PLift (∀ j < 116, good j) :=
  ⟨extend 115 g115.down (term (p:=641) (t:=1230) s641.down s1230.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g117 : PLift (∀ j < 117, good j) :=
  ⟨extend 116 g116.down (term (p:=643) (t:=22640) s643.down s22640.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g118 : PLift (∀ j < 118, good j) :=
  ⟨extend 117 g117.down (term (p:=647) (t:=28412) s647.down s28412.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g119 : PLift (∀ j < 119, good j) :=
  ⟨extend 118 g118.down (term (p:=653) (t:=9372) s653.down s9372.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g120 : PLift (∀ j < 120, good j) :=
  ⟨extend 119 g119.down (term (p:=659) (t:=644) s659.down s644.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g121 : PLift (∀ j < 121, good j) :=
  ⟨extend 120 g120.down (term (p:=661) (t:=10260) s661.down s10260.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g122 : PLift (∀ j < 122, good j) :=
  ⟨extend 121 g121.down (term (p:=673) (t:=500) s673.down s500.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g123 : PLift (∀ j < 123, good j) :=
  ⟨extend 122 g122.down (term (p:=677) (t:=4988) s677.down s4988.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g124 : PLift (∀ j < 124, good j) :=
  ⟨extend 123 g123.down (term (p:=683) (t:=992) s683.down s992.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g125 : PLift (∀ j < 125, good j) :=
  ⟨extend 124 g124.down (term (p:=691) (t:=5802) s691.down s5802.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g126 : PLift (∀ j < 126, good j) :=
  ⟨extend 125 g125.down (term (p:=701) (t:=8292) s701.down s8292.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g127 : PLift (∀ j < 127, good j) :=
  ⟨extend 126 g126.down (term (p:=709) (t:=140) s709.down s140.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g128 : PLift (∀ j < 128, good j) :=
  ⟨extend 127 g127.down (term (p:=719) (t:=3572) s719.down s3572.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g129 : PLift (∀ j < 129, good j) :=
  ⟨extend 128 g128.down (term (p:=727) (t:=1914) s727.down s1914.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g130 : PLift (∀ j < 130, good j) :=
  ⟨extend 129 g129.down (term (p:=733) (t:=1302) s733.down s1302.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g131 : PLift (∀ j < 131, good j) :=
  ⟨extend 130 g130.down (term (p:=739) (t:=1238) s739.down s1238.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g132 : PLift (∀ j < 132, good j) :=
  ⟨extend 131 g131.down (term (p:=743) (t:=12410) s743.down s12410.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g133 : PLift (∀ j < 133, good j) :=
  ⟨extend 132 g132.down (term (p:=751) (t:=942) s751.down s942.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g134 : PLift (∀ j < 134, good j) :=
  ⟨extend 133 g133.down (term (p:=757) (t:=8444) s757.down s8444.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g135 : PLift (∀ j < 135, good j) :=
  ⟨extend 134 g134.down (term (p:=761) (t:=22134) s761.down s22134.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g136 : PLift (∀ j < 136, good j) :=
  ⟨extend 135 g135.down (term (p:=769) (t:=11070) s769.down s11070.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g137 : PLift (∀ j < 137, good j) :=
  ⟨extend 136 g136.down (term (p:=773) (t:=1748) s773.down s1748.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g138 : PLift (∀ j < 138, good j) :=
  ⟨extend 137 g137.down (term (p:=787) (t:=2550) s787.down s2550.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g139 : PLift (∀ j < 139, good j) :=
  ⟨extend 138 g138.down (term (p:=797) (t:=6218) s797.down s6218.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g140 : PLift (∀ j < 140, good j) :=
  ⟨extend 139 g139.down (term (p:=809) (t:=152) s809.down s152.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g141 : PLift (∀ j < 141, good j) :=
  ⟨extend 140 g140.down (term (p:=811) (t:=972) s811.down s972.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g142 : PLift (∀ j < 142, good j) :=
  ⟨extend 141 g141.down (term (p:=821) (t:=2340) s821.down s2340.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g143 : PLift (∀ j < 143, good j) :=
  ⟨extend 142 g142.down (term (p:=823) (t:=444) s823.down s444.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g144 : PLift (∀ j < 144, good j) :=
  ⟨extend 143 g143.down (term (p:=827) (t:=2684) s827.down s2684.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g145 : PLift (∀ j < 145, good j) :=
  ⟨extend 144 g144.down (term (p:=829) (t:=12548) s829.down s12548.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g146 : PLift (∀ j < 146, good j) :=
  ⟨extend 145 g145.down (term (p:=839) (t:=1224) s839.down s1224.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g147 : PLift (∀ j < 147, good j) :=
  ⟨extend 146 g146.down (term (p:=853) (t:=6600) s853.down s6600.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g148 : PLift (∀ j < 148, good j) :=
  ⟨extend 147 g147.down (term (p:=857) (t:=15332) s857.down s15332.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g149 : PLift (∀ j < 149, good j) :=
  ⟨extend 148 g148.down (term (p:=859) (t:=4052) s859.down s4052.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g150 : PLift (∀ j < 150, good j) :=
  ⟨extend 149 g149.down (term (p:=863) (t:=3348) s863.down s3348.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g151 : PLift (∀ j < 151, good j) :=
  ⟨extend 150 g150.down (term (p:=877) (t:=6692) s877.down s6692.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g152 : PLift (∀ j < 152, good j) :=
  ⟨extend 151 g151.down (term (p:=881) (t:=5022) s881.down s5022.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g153 : PLift (∀ j < 153, good j) :=
  ⟨extend 152 g152.down (term (p:=883) (t:=12548) s883.down s12548.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g154 : PLift (∀ j < 154, good j) :=
  ⟨extend 153 g153.down (term (p:=887) (t:=14304) s887.down s14304.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g155 : PLift (∀ j < 155, good j) :=
  ⟨extend 154 g154.down (term (p:=907) (t:=9152) s907.down s9152.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g156 : PLift (∀ j < 156, good j) :=
  ⟨extend 155 g155.down (term (p:=911) (t:=23118) s911.down s23118.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g157 : PLift (∀ j < 157, good j) :=
  ⟨extend 156 g156.down (term (p:=919) (t:=15602) s919.down s15602.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g158 : PLift (∀ j < 158, good j) :=
  ⟨extend 157 g157.down (term (p:=929) (t:=7938) s929.down s7938.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g159 : PLift (∀ j < 159, good j) :=
  ⟨extend 158 g158.down (term (p:=937) (t:=28230) s937.down s28230.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g160 : PLift (∀ j < 160, good j) :=
  ⟨extend 159 g159.down (term (p:=941) (t:=3734) s941.down s3734.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g161 : PLift (∀ j < 161, good j) :=
  ⟨extend 160 g160.down (term (p:=947) (t:=6198) s947.down s6198.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g162 : PLift (∀ j < 162, good j) :=
  ⟨extend 161 g161.down (term (p:=953) (t:=3300) s953.down s3300.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g163 : PLift (∀ j < 163, good j) :=
  ⟨extend 162 g162.down (term (p:=967) (t:=11940) s967.down s11940.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g164 : PLift (∀ j < 164, good j) :=
  ⟨extend 163 g163.down (term (p:=971) (t:=23132) s971.down s23132.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g165 : PLift (∀ j < 165, good j) :=
  ⟨extend 164 g164.down (term (p:=977) (t:=13034) s977.down s13034.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g166 : PLift (∀ j < 166, good j) :=
  ⟨extend 165 g165.down (term (p:=983) (t:=524) s983.down s524.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g167 : PLift (∀ j < 167, good j) :=
  ⟨extend 166 g166.down (term (p:=991) (t:=1034) s991.down s1034.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g168 : PLift (∀ j < 168, good j) :=
  ⟨extend 167 g167.down (term (p:=997) (t:=21024) s997.down s21024.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g169 : PLift (∀ j < 169, good j) :=
  ⟨extend 168 g168.down (term (p:=1009) (t:=40094) s1009.down s40094.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g170 : PLift (∀ j < 170, good j) :=
  ⟨extend 169 g169.down (term (p:=1013) (t:=7790) s1013.down s7790.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g171 : PLift (∀ j < 171, good j) :=
  ⟨extend 170 g170.down (term (p:=1019) (t:=1088) s1019.down s1088.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g172 : PLift (∀ j < 172, good j) :=
  ⟨extend 171 g171.down (term (p:=1021) (t:=57204) s1021.down s57204.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g173 : PLift (∀ j < 173, good j) :=
  ⟨extend 172 g172.down (term (p:=1031) (t:=5652) s1031.down s5652.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g174 : PLift (∀ j < 174, good j) :=
  ⟨extend 173 g173.down (term (p:=1033) (t:=2028) s1033.down s2028.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g175 : PLift (∀ j < 175, good j) :=
  ⟨extend 174 g174.down (term (p:=1039) (t:=18044) s1039.down s18044.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g176 : PLift (∀ j < 176, good j) :=
  ⟨extend 175 g175.down (term (p:=1049) (t:=2384) s1049.down s2384.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g177 : PLift (∀ j < 177, good j) :=
  ⟨extend 176 g176.down (term (p:=1051) (t:=5882) s1051.down s5882.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g178 : PLift (∀ j < 178, good j) :=
  ⟨extend 177 g177.down (term (p:=1061) (t:=1362) s1061.down s1362.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g179 : PLift (∀ j < 179, good j) :=
  ⟨extend 178 g178.down (term (p:=1063) (t:=2798) s1063.down s2798.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g180 : PLift (∀ j < 180, good j) :=
  ⟨extend 179 g179.down (term (p:=1069) (t:=2142) s1069.down s2142.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g181 : PLift (∀ j < 181, good j) :=
  ⟨extend 180 g180.down (term (p:=1087) (t:=1908) s1087.down s1908.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g182 : PLift (∀ j < 182, good j) :=
  ⟨extend 181 g181.down (term (p:=1091) (t:=18458) s1091.down s18458.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g183 : PLift (∀ j < 183, good j) :=
  ⟨extend 182 g182.down (term (p:=1093) (t:=2940) s1093.down s2940.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g184 : PLift (∀ j < 184, good j) :=
  ⟨extend 183 g183.down (term (p:=1097) (t:=4958) s1097.down s4958.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g185 : PLift (∀ j < 185, good j) :=
  ⟨extend 184 g184.down (term (p:=1103) (t:=9392) s1103.down s9392.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g186 : PLift (∀ j < 186, good j) :=
  ⟨extend 185 g185.down (term (p:=1109) (t:=3548) s1109.down s3548.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g187 : PLift (∀ j < 187, good j) :=
  ⟨extend 186 g186.down (term (p:=1117) (t:=8364) s1117.down s8364.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g188 : PLift (∀ j < 188, good j) :=
  ⟨extend 187 g187.down (term (p:=1123) (t:=2820) s1123.down s2820.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g189 : PLift (∀ j < 189, good j) :=
  ⟨extend 188 g188.down (term (p:=1129) (t:=2090) s1129.down s2090.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g190 : PLift (∀ j < 190, good j) :=
  ⟨extend 189 g189.down (term (p:=1151) (t:=8082) s1151.down s8082.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g191 : PLift (∀ j < 191, good j) :=
  ⟨extend 190 g190.down (term (p:=1153) (t:=7704) s1153.down s7704.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g192 : PLift (∀ j < 192, good j) :=
  ⟨extend 191 g191.down (term (p:=1163) (t:=4722) s1163.down s4722.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g193 : PLift (∀ j < 193, good j) :=
  ⟨extend 192 g192.down (term (p:=1171) (t:=588) s1171.down s588.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g194 : PLift (∀ j < 194, good j) :=
  ⟨extend 193 g193.down (term (p:=1181) (t:=12044) s1181.down s12044.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g195 : PLift (∀ j < 195, good j) :=
  ⟨extend 194 g194.down (term (p:=1187) (t:=16662) s1187.down s16662.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g196 : PLift (∀ j < 196, good j) :=
  ⟨extend 195 g195.down (term (p:=1193) (t:=4722) s1193.down s4722.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g197 : PLift (∀ j < 197, good j) :=
  ⟨extend 196 g196.down (term (p:=1201) (t:=4094) s1201.down s4094.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g198 : PLift (∀ j < 198, good j) :=
  ⟨extend 197 g197.down (term (p:=1213) (t:=32370) s1213.down s32370.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g199 : PLift (∀ j < 199, good j) :=
  ⟨extend 198 g198.down (term (p:=1217) (t:=34314) s1217.down s34314.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g200 : PLift (∀ j < 200, good j) :=
  ⟨extend 199 g199.down (term (p:=1223) (t:=3002) s1223.down s3002.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g201 : PLift (∀ j < 201, good j) :=
  ⟨extend 200 g200.down (term (p:=1229) (t:=1638) s1229.down s1638.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g202 : PLift (∀ j < 202, good j) :=
  ⟨extend 201 g201.down (term (p:=1231) (t:=2754) s1231.down s2754.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g203 : PLift (∀ j < 203, good j) :=
  ⟨extend 202 g202.down (term (p:=1237) (t:=1020) s1237.down s1020.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g204 : PLift (∀ j < 204, good j) :=
  ⟨extend 203 g203.down (term (p:=1249) (t:=20270) s1249.down s20270.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g205 : PLift (∀ j < 205, good j) :=
  ⟨extend 204 g204.down (term (p:=1259) (t:=3798) s1259.down s3798.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g206 : PLift (∀ j < 206, good j) :=
  ⟨extend 205 g205.down (term (p:=1277) (t:=194) s1277.down s194.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g207 : PLift (∀ j < 207, good j) :=
  ⟨extend 206 g206.down (term (p:=1279) (t:=5190) s1279.down s5190.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g208 : PLift (∀ j < 208, good j) :=
  ⟨extend 207 g207.down (term (p:=1283) (t:=9740) s1283.down s9740.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g209 : PLift (∀ j < 209, good j) :=
  ⟨extend 208 g208.down (term (p:=1289) (t:=16562) s1289.down s16562.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g210 : PLift (∀ j < 210, good j) :=
  ⟨extend 209 g209.down (term (p:=1291) (t:=2268) s1291.down s2268.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g211 : PLift (∀ j < 211, good j) :=
  ⟨extend 210 g210.down (term (p:=1297) (t:=12302) s1297.down s12302.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g212 : PLift (∀ j < 212, good j) :=
  ⟨extend 211 g211.down (term (p:=1301) (t:=3168) s1301.down s3168.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g213 : PLift (∀ j < 213, good j) :=
  ⟨extend 212 g212.down (term (p:=1303) (t:=7794) s1303.down s7794.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g214 : PLift (∀ j < 214, good j) :=
  ⟨extend 213 g213.down (term (p:=1307) (t:=8234) s1307.down s8234.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g215 : PLift (∀ j < 215, good j) :=
  ⟨extend 214 g214.down (term (p:=1319) (t:=9818) s1319.down s9818.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g216 : PLift (∀ j < 216, good j) :=
  ⟨extend 215 g215.down (term (p:=1321) (t:=11252) s1321.down s11252.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g217 : PLift (∀ j < 217, good j) :=
  ⟨extend 216 g216.down (term (p:=1327) (t:=16938) s1327.down s16938.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g218 : PLift (∀ j < 218, good j) :=
  ⟨extend 217 g217.down (term (p:=1361) (t:=8222) s1361.down s8222.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g219 : PLift (∀ j < 219, good j) :=
  ⟨extend 218 g218.down (term (p:=1367) (t:=3720) s1367.down s3720.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g220 : PLift (∀ j < 220, good j) :=
  ⟨extend 219 g219.down (term (p:=1373) (t:=33462) s1373.down s33462.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g221 : PLift (∀ j < 221, good j) :=
  ⟨extend 220 g220.down (term (p:=1381) (t:=4520) s1381.down s4520.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g222 : PLift (∀ j < 222, good j) :=
  ⟨extend 221 g221.down (term (p:=1399) (t:=44270) s1399.down s44270.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g223 : PLift (∀ j < 223, good j) :=
  ⟨extend 222 g222.down (term (p:=1409) (t:=200) s1409.down s200.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g224 : PLift (∀ j < 224, good j) :=
  ⟨extend 223 g223.down (term (p:=1423) (t:=4508) s1423.down s4508.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g225 : PLift (∀ j < 225, good j) :=
  ⟨extend 224 g224.down (term (p:=1427) (t:=5232) s1427.down s5232.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g226 : PLift (∀ j < 226, good j) :=
  ⟨extend 225 g225.down (term (p:=1429) (t:=4814) s1429.down s4814.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g227 : PLift (∀ j < 227, good j) :=
  ⟨extend 226 g226.down (term (p:=1433) (t:=3582) s1433.down s3582.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g228 : PLift (∀ j < 228, good j) :=
  ⟨extend 227 g227.down (term (p:=1439) (t:=1710) s1439.down s1710.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g229 : PLift (∀ j < 229, good j) :=
  ⟨extend 228 g228.down (term (p:=1447) (t:=12434) s1447.down s12434.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g230 : PLift (∀ j < 230, good j) :=
  ⟨extend 229 g229.down (term (p:=1451) (t:=12504) s1451.down s12504.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g231 : PLift (∀ j < 231, good j) :=
  ⟨extend 230 g230.down (term (p:=1453) (t:=10772) s1453.down s10772.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g232 : PLift (∀ j < 232, good j) :=
  ⟨extend 231 g231.down (term (p:=1459) (t:=73310) s1459.down s73310.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g233 : PLift (∀ j < 233, good j) :=
  ⟨extend 232 g232.down (term (p:=1471) (t:=5738) s1471.down s5738.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g234 : PLift (∀ j < 234, good j) :=
  ⟨extend 233 g233.down (term (p:=1481) (t:=2154) s1481.down s2154.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g235 : PLift (∀ j < 235, good j) :=
  ⟨extend 234 g234.down (term (p:=1483) (t:=11904) s1483.down s11904.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g236 : PLift (∀ j < 236, good j) :=
  ⟨extend 235 g235.down (term (p:=1487) (t:=24684) s1487.down s24684.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g237 : PLift (∀ j < 237, good j) :=
  ⟨extend 236 g236.down (term (p:=1489) (t:=26450) s1489.down s26450.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g238 : PLift (∀ j < 238, good j) :=
  ⟨extend 237 g237.down (term (p:=1493) (t:=7412) s1493.down s7412.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g239 : PLift (∀ j < 239, good j) :=
  ⟨extend 238 g238.down (term (p:=1499) (t:=12968) s1499.down s12968.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g240 : PLift (∀ j < 240, good j) :=
  ⟨extend 239 g239.down (term (p:=1511) (t:=3000) s1511.down s3000.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g241 : PLift (∀ j < 241, good j) :=
  ⟨extend 240 g240.down (term (p:=1523) (t:=1812) s1523.down s1812.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g242 : PLift (∀ j < 242, good j) :=
  ⟨extend 241 g241.down (term (p:=1531) (t:=6380) s1531.down s6380.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g243 : PLift (∀ j < 243, good j) :=
  ⟨extend 242 g242.down (term (p:=1543) (t:=398) s1543.down s398.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g244 : PLift (∀ j < 244, good j) :=
  ⟨extend 243 g243.down (term (p:=1549) (t:=15078) s1549.down s15078.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g245 : PLift (∀ j < 245, good j) :=
  ⟨extend 244 g244.down (term (p:=1553) (t:=2130) s1553.down s2130.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g246 : PLift (∀ j < 246, good j) :=
  ⟨extend 245 g245.down (term (p:=1559) (t:=25118) s1559.down s25118.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g247 : PLift (∀ j < 247, good j) :=
  ⟨extend 246 g246.down (term (p:=1567) (t:=52182) s1567.down s52182.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g248 : PLift (∀ j < 248, good j) :=
  ⟨extend 247 g247.down (term (p:=1571) (t:=25154) s1571.down s25154.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g249 : PLift (∀ j < 249, good j) :=
  ⟨extend 248 g248.down (term (p:=1579) (t:=9404) s1579.down s9404.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g250 : PLift (∀ j < 250, good j) :=
  ⟨extend 249 g249.down (term (p:=1583) (t:=27408) s1583.down s27408.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g251 : PLift (∀ j < 251, good j) :=
  ⟨extend 250 g250.down (term (p:=1597) (t:=28182) s1597.down s28182.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g252 : PLift (∀ j < 252, good j) :=
  ⟨extend 251 g251.down (term (p:=1601) (t:=20354) s1601.down s20354.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g253 : PLift (∀ j < 253, good j) :=
  ⟨extend 252 g252.down (term (p:=1607) (t:=1010) s1607.down s1010.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g254 : PLift (∀ j < 254, good j) :=
  ⟨extend 253 g253.down (term (p:=1609) (t:=2054) s1609.down s2054.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g255 : PLift (∀ j < 255, good j) :=
  ⟨extend 254 g254.down (term (p:=1613) (t:=10568) s1613.down s10568.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g256 : PLift (∀ j < 256, good j) :=
  ⟨extend 255 g255.down (term (p:=1619) (t:=2658) s1619.down s2658.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g257 : PLift (∀ j < 257, good j) :=
  ⟨extend 256 g256.down (term (p:=1621) (t:=6552) s1621.down s6552.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g258 : PLift (∀ j < 258, good j) :=
  ⟨extend 257 g257.down (term (p:=1627) (t:=1790) s1627.down s1790.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g259 : PLift (∀ j < 259, good j) :=
  ⟨extend 258 g258.down (term (p:=1637) (t:=9614) s1637.down s9614.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g260 : PLift (∀ j < 260, good j) :=
  ⟨extend 259 g259.down (term (p:=1657) (t:=360) s1657.down s360.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g261 : PLift (∀ j < 261, good j) :=
  ⟨extend 260 g260.down (term (p:=1663) (t:=33740) s1663.down s33740.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g262 : PLift (∀ j < 262, good j) :=
  ⟨extend 261 g261.down (term (p:=1667) (t:=12348) s1667.down s12348.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g263 : PLift (∀ j < 263, good j) :=
  ⟨extend 262 g262.down (term (p:=1669) (t:=11384) s1669.down s11384.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g264 : PLift (∀ j < 264, good j) :=
  ⟨extend 263 g263.down (term (p:=1693) (t:=6522) s1693.down s6522.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g265 : PLift (∀ j < 265, good j) :=
  ⟨extend 264 g264.down (term (p:=1697) (t:=17808) s1697.down s17808.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g266 : PLift (∀ j < 266, good j) :=
  ⟨extend 265 g265.down (term (p:=1699) (t:=15650) s1699.down s15650.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g267 : PLift (∀ j < 267, good j) :=
  ⟨extend 266 g266.down (term (p:=1709) (t:=2664) s1709.down s2664.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g268 : PLift (∀ j < 268, good j) :=
  ⟨extend 267 g267.down (term (p:=1721) (t:=19214) s1721.down s19214.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g269 : PLift (∀ j < 269, good j) :=
  ⟨extend 268 g268.down (term (p:=1723) (t:=52238) s1723.down s52238.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g270 : PLift (∀ j < 270, good j) :=
  ⟨extend 269 g269.down (term (p:=1733) (t:=20358) s1733.down s20358.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g271 : PLift (∀ j < 271, good j) :=
  ⟨extend 270 g270.down (term (p:=1741) (t:=5348) s1741.down s5348.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g272 : PLift (∀ j < 272, good j) :=
  ⟨extend 271 g271.down (term (p:=1747) (t:=42408) s1747.down s42408.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g273 : PLift (∀ j < 273, good j) :=
  ⟨extend 272 g272.down (term (p:=1753) (t:=25658) s1753.down s25658.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g274 : PLift (∀ j < 274, good j) :=
  ⟨extend 273 g273.down (term (p:=1759) (t:=1188) s1759.down s1188.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g275 : PLift (∀ j < 275, good j) :=
  ⟨extend 274 g274.down (term (p:=1777) (t:=15648) s1777.down s15648.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g276 : PLift (∀ j < 276, good j) :=
  ⟨extend 275 g275.down (term (p:=1783) (t:=1118) s1783.down s1118.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g277 : PLift (∀ j < 277, good j) :=
  ⟨extend 276 g276.down (term (p:=1787) (t:=6068) s1787.down s6068.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g278 : PLift (∀ j < 278, good j) :=
  ⟨extend 277 g277.down (term (p:=1789) (t:=27794) s1789.down s27794.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g279 : PLift (∀ j < 279, good j) :=
  ⟨extend 278 g278.down (term (p:=1801) (t:=3660) s1801.down s3660.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g280 : PLift (∀ j < 280, good j) :=
  ⟨extend 279 g279.down (term (p:=1811) (t:=822) s1811.down s822.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g281 : PLift (∀ j < 281, good j) :=
  ⟨extend 280 g280.down (term (p:=1823) (t:=4202) s1823.down s4202.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g282 : PLift (∀ j < 282, good j) :=
  ⟨extend 281 g281.down (term (p:=1831) (t:=600) s1831.down s600.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g283 : PLift (∀ j < 283, good j) :=
  ⟨extend 282 g282.down (term (p:=1847) (t:=2000) s1847.down s2000.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g284 : PLift (∀ j < 284, good j) :=
  ⟨extend 283 g283.down (term (p:=1861) (t:=18128) s1861.down s18128.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g285 : PLift (∀ j < 285, good j) :=
  ⟨extend 284 g284.down (term (p:=1867) (t:=14010) s1867.down s14010.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g286 : PLift (∀ j < 286, good j) :=
  ⟨extend 285 g285.down (term (p:=1871) (t:=7128) s1871.down s7128.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g287 : PLift (∀ j < 287, good j) :=
  ⟨extend 286 g286.down (term (p:=1873) (t:=44520) s1873.down s44520.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g288 : PLift (∀ j < 288, good j) :=
  ⟨extend 287 g287.down (term (p:=1877) (t:=13050) s1877.down s13050.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g289 : PLift (∀ j < 289, good j) :=
  ⟨extend 288 g288.down (term (p:=1879) (t:=510) s1879.down s510.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g290 : PLift (∀ j < 290, good j) :=
  ⟨extend 289 g289.down (term (p:=1889) (t:=16448) s1889.down s16448.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g291 : PLift (∀ j < 291, good j) :=
  ⟨extend 290 g290.down (term (p:=1901) (t:=984) s1901.down s984.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g292 : PLift (∀ j < 292, good j) :=
  ⟨extend 291 g291.down (term (p:=1907) (t:=29210) s1907.down s29210.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g293 : PLift (∀ j < 293, good j) :=
  ⟨extend 292 g292.down (term (p:=1913) (t:=51680) s1913.down s51680.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g294 : PLift (∀ j < 294, good j) :=
  ⟨extend 293 g293.down (term (p:=1931) (t:=26108) s1931.down s26108.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g295 : PLift (∀ j < 295, good j) :=
  ⟨extend 294 g294.down (term (p:=1933) (t:=1232) s1933.down s1232.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g296 : PLift (∀ j < 296, good j) :=
  ⟨extend 295 g295.down (term (p:=1949) (t:=10142) s1949.down s10142.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g297 : PLift (∀ j < 297, good j) :=
  ⟨extend 296 g296.down (term (p:=1951) (t:=11550) s1951.down s11550.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g298 : PLift (∀ j < 298, good j) :=
  ⟨extend 297 g297.down (term (p:=1973) (t:=4952) s1973.down s4952.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g299 : PLift (∀ j < 299, good j) :=
  ⟨extend 298 g298.down (term (p:=1979) (t:=7902) s1979.down s7902.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g300 : PLift (∀ j < 300, good j) :=
  ⟨extend 299 g299.down (term (p:=1987) (t:=19302) s1987.down s19302.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g301 : PLift (∀ j < 301, good j) :=
  ⟨extend 300 g300.down (term (p:=1993) (t:=20682) s1993.down s20682.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g302 : PLift (∀ j < 302, good j) :=
  ⟨extend 301 g301.down (term (p:=1997) (t:=19610) s1997.down s19610.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g303 : PLift (∀ j < 303, good j) :=
  ⟨extend 302 g302.down (term (p:=1999) (t:=23912) s1999.down s23912.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g304 : PLift (∀ j < 304, good j) :=
  ⟨extend 303 g303.down (term (p:=2003) (t:=1658) s2003.down s1658.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g305 : PLift (∀ j < 305, good j) :=
  ⟨extend 304 g304.down (term (p:=2011) (t:=8564) s2011.down s8564.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g306 : PLift (∀ j < 306, good j) :=
  ⟨extend 305 g305.down (term (p:=2017) (t:=28808) s2017.down s28808.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g307 : PLift (∀ j < 307, good j) :=
  ⟨extend 306 g306.down (term (p:=2027) (t:=252) s2027.down s252.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g308 : PLift (∀ j < 308, good j) :=
  ⟨extend 307 g307.down (term (p:=2029) (t:=25448) s2029.down s25448.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g309 : PLift (∀ j < 309, good j) :=
  ⟨extend 308 g308.down (term (p:=2039) (t:=26778) s2039.down s26778.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g310 : PLift (∀ j < 310, good j) :=
  ⟨extend 309 g309.down (term (p:=2053) (t:=3360) s2053.down s3360.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g311 : PLift (∀ j < 311, good j) :=
  ⟨extend 310 g310.down (term (p:=2063) (t:=1500) s2063.down s1500.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g312 : PLift (∀ j < 312, good j) :=
  ⟨extend 311 g311.down (term (p:=2069) (t:=21032) s2069.down s21032.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g313 : PLift (∀ j < 313, good j) :=
  ⟨extend 312 g312.down (term (p:=2081) (t:=12968) s2081.down s12968.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g314 : PLift (∀ j < 314, good j) :=
  ⟨extend 313 g313.down (term (p:=2083) (t:=29684) s2083.down s29684.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g315 : PLift (∀ j < 315, good j) :=
  ⟨extend 314 g314.down (term (p:=2087) (t:=22752) s2087.down s22752.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g316 : PLift (∀ j < 316, good j) :=
  ⟨extend 315 g315.down (term (p:=2089) (t:=45590) s2089.down s45590.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g317 : PLift (∀ j < 317, good j) :=
  ⟨extend 316 g316.down (term (p:=2099) (t:=32084) s2099.down s32084.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g318 : PLift (∀ j < 318, good j) :=
  ⟨extend 317 g317.down (term (p:=2111) (t:=6144) s2111.down s6144.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g319 : PLift (∀ j < 319, good j) :=
  ⟨extend 318 g318.down (term (p:=2113) (t:=32790) s2113.down s32790.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g320 : PLift (∀ j < 320, good j) :=
  ⟨extend 319 g319.down (term (p:=2129) (t:=13670) s2129.down s13670.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g321 : PLift (∀ j < 321, good j) :=
  ⟨extend 320 g320.down (term (p:=2131) (t:=660) s2131.down s660.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g322 : PLift (∀ j < 322, good j) :=
  ⟨extend 321 g321.down (term (p:=2137) (t:=36900) s2137.down s36900.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g323 : PLift (∀ j < 323, good j) :=
  ⟨extend 322 g322.down (term (p:=2141) (t:=13314) s2141.down s13314.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g324 : PLift (∀ j < 324, good j) :=
  ⟨extend 323 g323.down (term (p:=2143) (t:=10800) s2143.down s10800.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g325 : PLift (∀ j < 325, good j) :=
  ⟨extend 324 g324.down (term (p:=2153) (t:=1880) s2153.down s1880.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g326 : PLift (∀ j < 326, good j) :=
  ⟨extend 325 g325.down (term (p:=2161) (t:=8528) s2161.down s8528.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g327 : PLift (∀ j < 327, good j) :=
  ⟨extend 326 g326.down (term (p:=2179) (t:=16140) s2179.down s16140.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g328 : PLift (∀ j < 328, good j) :=
  ⟨extend 327 g327.down (term (p:=2203) (t:=30048) s2203.down s30048.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g329 : PLift (∀ j < 329, good j) :=
  ⟨extend 328 g328.down (term (p:=2207) (t:=29222) s2207.down s29222.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g330 : PLift (∀ j < 330, good j) :=
  ⟨extend 329 g329.down (term (p:=2213) (t:=51204) s2213.down s51204.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g331 : PLift (∀ j < 331, good j) :=
  ⟨extend 330 g330.down (term (p:=2221) (t:=5408) s2221.down s5408.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g332 : PLift (∀ j < 332, good j) :=
  ⟨extend 331 g331.down (term (p:=2237) (t:=23168) s2237.down s23168.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g333 : PLift (∀ j < 333, good j) :=
  ⟨extend 332 g332.down (term (p:=2239) (t:=19404) s2239.down s19404.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g334 : PLift (∀ j < 334, good j) :=
  ⟨extend 333 g333.down (term (p:=2243) (t:=5744) s2243.down s5744.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g335 : PLift (∀ j < 335, good j) :=
  ⟨extend 334 g334.down (term (p:=2251) (t:=41342) s2251.down s41342.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g336 : PLift (∀ j < 336, good j) :=
  ⟨extend 335 g335.down (term (p:=2267) (t:=1890) s2267.down s1890.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g337 : PLift (∀ j < 337, good j) :=
  ⟨extend 336 g336.down (term (p:=2269) (t:=17240) s2269.down s17240.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g338 : PLift (∀ j < 338, good j) :=
  ⟨extend 337 g337.down (term (p:=2273) (t:=3450) s2273.down s3450.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g339 : PLift (∀ j < 339, good j) :=
  ⟨extend 338 g338.down (term (p:=2281) (t:=29148) s2281.down s29148.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g340 : PLift (∀ j < 340, good j) :=
  ⟨extend 339 g339.down (term (p:=2287) (t:=17714) s2287.down s17714.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g341 : PLift (∀ j < 341, good j) :=
  ⟨extend 340 g340.down (term (p:=2293) (t:=9014) s2293.down s9014.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g342 : PLift (∀ j < 342, good j) :=
  ⟨extend 341 g341.down (term (p:=2297) (t:=1754) s2297.down s1754.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g343 : PLift (∀ j < 343, good j) :=
  ⟨extend 342 g342.down (term (p:=2309) (t:=3542) s2309.down s3542.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g344 : PLift (∀ j < 344, good j) :=
  ⟨extend 343 g343.down (term (p:=2311) (t:=3930) s2311.down s3930.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g345 : PLift (∀ j < 345, good j) :=
  ⟨extend 344 g344.down (term (p:=2333) (t:=51972) s2333.down s51972.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g346 : PLift (∀ j < 346, good j) :=
  ⟨extend 345 g345.down (term (p:=2339) (t:=45128) s2339.down s45128.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g347 : PLift (∀ j < 347, good j) :=
  ⟨extend 346 g346.down (term (p:=2341) (t:=6092) s2341.down s6092.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g348 : PLift (∀ j < 348, good j) :=
  ⟨extend 347 g347.down (term (p:=2347) (t:=21962) s2347.down s21962.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g349 : PLift (∀ j < 349, good j) :=
  ⟨extend 348 g348.down (term (p:=2351) (t:=79140) s2351.down s79140.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g350 : PLift (∀ j < 350, good j) :=
  ⟨extend 349 g349.down (term (p:=2357) (t:=12422) s2357.down s12422.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g351 : PLift (∀ j < 351, good j) :=
  ⟨extend 350 g350.down (term (p:=2371) (t:=2180) s2371.down s2180.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g352 : PLift (∀ j < 352, good j) :=
  ⟨extend 351 g351.down (term (p:=2377) (t:=42188) s2377.down s42188.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g353 : PLift (∀ j < 353, good j) :=
  ⟨extend 352 g352.down (term (p:=2381) (t:=41078) s2381.down s41078.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g354 : PLift (∀ j < 354, good j) :=
  ⟨extend 353 g353.down (term (p:=2383) (t:=17940) s2383.down s17940.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g355 : PLift (∀ j < 355, good j) :=
  ⟨extend 354 g354.down (term (p:=2389) (t:=43892) s2389.down s43892.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g356 : PLift (∀ j < 356, good j) :=
  ⟨extend 355 g355.down (term (p:=2393) (t:=20550) s2393.down s20550.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g357 : PLift (∀ j < 357, good j) :=
  ⟨extend 356 g356.down (term (p:=2399) (t:=21800) s2399.down s21800.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g358 : PLift (∀ j < 358, good j) :=
  ⟨extend 357 g357.down (term (p:=2411) (t:=33564) s2411.down s33564.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g359 : PLift (∀ j < 359, good j) :=
  ⟨extend 358 g358.down (term (p:=2417) (t:=48464) s2417.down s48464.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g360 : PLift (∀ j < 360, good j) :=
  ⟨extend 359 g359.down (term (p:=2423) (t:=20750) s2423.down s20750.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g361 : PLift (∀ j < 361, good j) :=
  ⟨extend 360 g360.down (term (p:=2437) (t:=37202) s2437.down s37202.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g362 : PLift (∀ j < 362, good j) :=
  ⟨extend 361 g361.down (term (p:=2441) (t:=2070) s2441.down s2070.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g363 : PLift (∀ j < 363, good j) :=
  ⟨extend 362 g362.down (term (p:=2447) (t:=36900) s2447.down s36900.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g364 : PLift (∀ j < 364, good j) :=
  ⟨extend 363 g363.down (term (p:=2459) (t:=17714) s2459.down s17714.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g365 : PLift (∀ j < 365, good j) :=
  ⟨extend 364 g364.down (term (p:=2467) (t:=10502) s2467.down s10502.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g366 : PLift (∀ j < 366, good j) :=
  ⟨extend 365 g365.down (term (p:=2473) (t:=8148) s2473.down s8148.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g367 : PLift (∀ j < 367, good j) :=
  ⟨extend 366 g366.down (term (p:=2477) (t:=32604) s2477.down s32604.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g368 : PLift (∀ j < 368, good j) :=
  ⟨extend 367 g367.down (term (p:=2503) (t:=27240) s2503.down s27240.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g369 : PLift (∀ j < 369, good j) :=
  ⟨extend 368 g368.down (term (p:=2521) (t:=22112) s2521.down s22112.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g370 : PLift (∀ j < 370, good j) :=
  ⟨extend 369 g369.down (term (p:=2531) (t:=1070) s2531.down s1070.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g371 : PLift (∀ j < 371, good j) :=
  ⟨extend 370 g370.down (term (p:=2539) (t:=11780) s2539.down s11780.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g372 : PLift (∀ j < 372, good j) :=
  ⟨extend 371 g371.down (term (p:=2543) (t:=31152) s2543.down s31152.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g373 : PLift (∀ j < 373, good j) :=
  ⟨extend 372 g372.down (term (p:=2549) (t:=8312) s2549.down s8312.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g374 : PLift (∀ j < 374, good j) :=
  ⟨extend 373 g373.down (term (p:=2551) (t:=3710) s2551.down s3710.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g375 : PLift (∀ j < 375, good j) :=
  ⟨extend 374 g374.down (term (p:=2557) (t:=100748) s2557.down s100748.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g376 : PLift (∀ j < 376, good j) :=
  ⟨extend 375 g375.down (term (p:=2579) (t:=33614) s2579.down s33614.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g377 : PLift (∀ j < 377, good j) :=
  ⟨extend 376 g376.down (term (p:=2591) (t:=16448) s2591.down s16448.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g378 : PLift (∀ j < 378, good j) :=
  ⟨extend 377 g377.down (term (p:=2593) (t:=1130) s2593.down s1130.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g379 : PLift (∀ j < 379, good j) :=
  ⟨extend 378 g378.down (term (p:=2609) (t:=18900) s2609.down s18900.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g380 : PLift (∀ j < 380, good j) :=
  ⟨extend 379 g379.down (term (p:=2617) (t:=26988) s2617.down s26988.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g381 : PLift (∀ j < 381, good j) :=
  ⟨extend 380 g380.down (term (p:=2621) (t:=40824) s2621.down s40824.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g382 : PLift (∀ j < 382, good j) :=
  ⟨extend 381 g381.down (term (p:=2633) (t:=21284) s2633.down s21284.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g383 : PLift (∀ j < 383, good j) :=
  ⟨extend 382 g382.down (term (p:=2647) (t:=17468) s2647.down s17468.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g384 : PLift (∀ j < 384, good j) :=
  ⟨extend 383 g383.down (term (p:=2657) (t:=41162) s2657.down s41162.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g385 : PLift (∀ j < 385, good j) :=
  ⟨extend 384 g384.down (term (p:=2659) (t:=2138) s2659.down s2138.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g386 : PLift (∀ j < 386, good j) :=
  ⟨extend 385 g385.down (term (p:=2663) (t:=24330) s2663.down s24330.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g387 : PLift (∀ j < 387, good j) :=
  ⟨extend 386 g386.down (term (p:=2671) (t:=1482) s2671.down s1482.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g388 : PLift (∀ j < 388, good j) :=
  ⟨extend 387 g387.down (term (p:=2677) (t:=1994) s2677.down s1994.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g389 : PLift (∀ j < 389, good j) :=
  ⟨extend 388 g388.down (term (p:=2683) (t:=23228) s2683.down s23228.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g390 : PLift (∀ j < 390, good j) :=
  ⟨extend 389 g389.down (term (p:=2687) (t:=11412) s2687.down s11412.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g391 : PLift (∀ j < 391, good j) :=
  ⟨extend 390 g390.down (term (p:=2689) (t:=2580) s2689.down s2580.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g392 : PLift (∀ j < 392, good j) :=
  ⟨extend 391 g391.down (term (p:=2693) (t:=28440) s2693.down s28440.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g393 : PLift (∀ j < 393, good j) :=
  ⟨extend 392 g392.down (term (p:=2699) (t:=54288) s2699.down s54288.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g394 : PLift (∀ j < 394, good j) :=
  ⟨extend 393 g393.down (term (p:=2707) (t:=31568) s2707.down s31568.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g395 : PLift (∀ j < 395, good j) :=
  ⟨extend 394 g394.down (term (p:=2711) (t:=6258) s2711.down s6258.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g396 : PLift (∀ j < 396, good j) :=
  ⟨extend 395 g395.down (term (p:=2713) (t:=9834) s2713.down s9834.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

private def g397 : PLift (∀ j < 397, good j) :=
  ⟨extend 396 g396.down (term (p:=2719) (t:=1110) s2719.down s1110.down (by decide +kernel) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g398 : PLift (∀ j < 398, good j) :=
  ⟨extend 397 g397.down (term (p:=2729) (t:=6318) s2729.down s6318.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g399 : PLift (∀ j < 399, good j) :=
  ⟨extend 398 g398.down (term (p:=2731) (t:=24470) s2731.down s24470.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g400 : PLift (∀ j < 400, good j) :=
  ⟨extend 399 g399.down (term (p:=2741) (t:=32354) s2741.down s32354.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g401 : PLift (∀ j < 401, good j) :=
  ⟨extend 400 g400.down (term (p:=2749) (t:=21012) s2749.down s21012.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g402 : PLift (∀ j < 402, good j) :=
  ⟨extend 401 g401.down (term (p:=2753) (t:=11924) s2753.down s11924.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g403 : PLift (∀ j < 403, good j) :=
  ⟨extend 402 g402.down (term (p:=2767) (t:=24414) s2767.down s24414.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g404 : PLift (∀ j < 404, good j) :=
  ⟨extend 403 g403.down (term (p:=2777) (t:=7878) s2777.down s7878.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g405 : PLift (∀ j < 405, good j) :=
  ⟨extend 404 g404.down (term (p:=2789) (t:=14732) s2789.down s14732.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g406 : PLift (∀ j < 406, good j) :=
  ⟨extend 405 g405.down (term (p:=2791) (t:=16362) s2791.down s16362.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g407 : PLift (∀ j < 407, good j) :=
  ⟨extend 406 g406.down (term (p:=2797) (t:=61934) s2797.down s61934.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g408 : PLift (∀ j < 408, good j) :=
  ⟨extend 407 g407.down (term (p:=2801) (t:=16452) s2801.down s16452.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g409 : PLift (∀ j < 409, good j) :=
  ⟨extend 408 g408.down (term (p:=2803) (t:=77238) s2803.down s77238.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g410 : PLift (∀ j < 410, good j) :=
  ⟨extend 409 g409.down (term (p:=2819) (t:=9068) s2819.down s9068.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g411 : PLift (∀ j < 411, good j) :=
  ⟨extend 410 g410.down (term (p:=2833) (t:=2544) s2833.down s2544.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g412 : PLift (∀ j < 412, good j) :=
  ⟨extend 411 g411.down (term (p:=2837) (t:=31602) s2837.down s31602.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g413 : PLift (∀ j < 413, good j) :=
  ⟨extend 412 g412.down (term (p:=2843) (t:=25454) s2843.down s25454.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g414 : PLift (∀ j < 414, good j) :=
  ⟨extend 413 g413.down (term (p:=2851) (t:=828) s2851.down s828.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g415 : PLift (∀ j < 415, good j) :=
  ⟨extend 414 g414.down (term (p:=2857) (t:=60344) s2857.down s60344.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g416 : PLift (∀ j < 416, good j) :=
  ⟨extend 415 g415.down (term (p:=2861) (t:=33470) s2861.down s33470.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g417 : PLift (∀ j < 417, good j) :=
  ⟨extend 416 g416.down (term (p:=2879) (t:=3644) s2879.down s3644.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g418 : PLift (∀ j < 418, good j) :=
  ⟨extend 417 g417.down (term (p:=2887) (t:=948) s2887.down s948.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g419 : PLift (∀ j < 419, good j) :=
  ⟨extend 418 g418.down (term (p:=2897) (t:=19088) s2897.down s19088.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g420 : PLift (∀ j < 420, good j) :=
  ⟨extend 419 g419.down (term (p:=2903) (t:=20270) s2903.down s20270.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g421 : PLift (∀ j < 421, good j) :=
  ⟨extend 420 g420.down (term (p:=2909) (t:=26042) s2909.down s26042.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g422 : PLift (∀ j < 422, good j) :=
  ⟨extend 421 g421.down (term (p:=2917) (t:=17490) s2917.down s17490.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g423 : PLift (∀ j < 423, good j) :=
  ⟨extend 422 g422.down (term (p:=2927) (t:=28028) s2927.down s28028.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g424 : PLift (∀ j < 424, good j) :=
  ⟨extend 423 g423.down (term (p:=2939) (t:=17108) s2939.down s17108.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g425 : PLift (∀ j < 425, good j) :=
  ⟨extend 424 g424.down (term (p:=2953) (t:=4020) s2953.down s4020.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g426 : PLift (∀ j < 426, good j) :=
  ⟨extend 425 g425.down (term (p:=2957) (t:=35924) s2957.down s35924.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g427 : PLift (∀ j < 427, good j) :=
  ⟨extend 426 g426.down (term (p:=2963) (t:=1598) s2963.down s1598.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g428 : PLift (∀ j < 428, good j) :=
  ⟨extend 427 g427.down (term (p:=2969) (t:=21564) s2969.down s21564.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g429 : PLift (∀ j < 429, good j) :=
  ⟨extend 428 g428.down (term (p:=2971) (t:=11058) s2971.down s11058.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g430 : PLift (∀ j < 430, good j) :=
  ⟨extend 429 g429.down (term (p:=2999) (t:=45434) s2999.down s45434.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g431 : PLift (∀ j < 431, good j) :=
  ⟨extend 430 g430.down (term (p:=3001) (t:=12504) s3001.down s12504.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g432 : PLift (∀ j < 432, good j) :=
  ⟨extend 431 g431.down (term (p:=3011) (t:=9342) s3011.down s9342.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g433 : PLift (∀ j < 433, good j) :=
  ⟨extend 432 g432.down (term (p:=3019) (t:=18618) s3019.down s18618.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g434 : PLift (∀ j < 434, good j) :=
  ⟨extend 433 g433.down (term (p:=3023) (t:=36008) s3023.down s36008.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g435 : PLift (∀ j < 435, good j) :=
  ⟨extend 434 g434.down (term (p:=3037) (t:=23670) s3037.down s23670.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g436 : PLift (∀ j < 436, good j) :=
  ⟨extend 435 g435.down (term (p:=3041) (t:=10260) s3041.down s10260.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g437 : PLift (∀ j < 437, good j) :=
  ⟨extend 436 g436.down (term (p:=3049) (t:=88212) s3049.down s88212.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g438 : PLift (∀ j < 438, good j) :=
  ⟨extend 437 g437.down (term (p:=3061) (t:=16832) s3061.down s16832.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g439 : PLift (∀ j < 439, good j) :=
  ⟨extend 438 g438.down (term (p:=3067) (t:=16650) s3067.down s16650.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g440 : PLift (∀ j < 440, good j) :=
  ⟨extend 439 g439.down (term (p:=3079) (t:=52904) s3079.down s52904.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g441 : PLift (∀ j < 441, good j) :=
  ⟨extend 440 g440.down (term (p:=3083) (t:=21768) s3083.down s21768.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g442 : PLift (∀ j < 442, good j) :=
  ⟨extend 441 g441.down (term (p:=3089) (t:=68814) s3089.down s68814.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g443 : PLift (∀ j < 443, good j) :=
  ⟨extend 442 g442.down (term (p:=3109) (t:=2768) s3109.down s2768.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g444 : PLift (∀ j < 444, good j) :=
  ⟨extend 443 g443.down (term (p:=3119) (t:=45344) s3119.down s45344.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g445 : PLift (∀ j < 445, good j) :=
  ⟨extend 444 g444.down (term (p:=3121) (t:=3614) s3121.down s3614.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g446 : PLift (∀ j < 446, good j) :=
  ⟨extend 445 g445.down (term (p:=3137) (t:=21180) s3137.down s21180.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g447 : PLift (∀ j < 447, good j) :=
  ⟨extend 446 g446.down (term (p:=3163) (t:=35870) s3163.down s35870.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g448 : PLift (∀ j < 448, good j) :=
  ⟨extend 447 g447.down (term (p:=3167) (t:=3188) s3167.down s3188.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g449 : PLift (∀ j < 449, good j) :=
  ⟨extend 448 g448.down (term (p:=3169) (t:=258) s3169.down s258.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g450 : PLift (∀ j < 450, good j) :=
  ⟨extend 449 g449.down (term (p:=3181) (t:=29474) s3181.down s29474.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g451 : PLift (∀ j < 451, good j) :=
  ⟨extend 450 g450.down (term (p:=3187) (t:=4904) s3187.down s4904.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g452 : PLift (∀ j < 452, good j) :=
  ⟨extend 451 g451.down (term (p:=3191) (t:=15512) s3191.down s15512.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g453 : PLift (∀ j < 453, good j) :=
  ⟨extend 452 g452.down (term (p:=3203) (t:=71318) s3203.down s71318.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g454 : PLift (∀ j < 454, good j) :=
  ⟨extend 453 g453.down (term (p:=3209) (t:=23030) s3209.down s23030.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g455 : PLift (∀ j < 455, good j) :=
  ⟨extend 454 g454.down (term (p:=3217) (t:=10070) s3217.down s10070.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g456 : PLift (∀ j < 456, good j) :=
  ⟨extend 455 g455.down (term (p:=3221) (t:=39192) s3221.down s39192.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g457 : PLift (∀ j < 457, good j) :=
  ⟨extend 456 g456.down (term (p:=3229) (t:=52104) s3229.down s52104.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g458 : PLift (∀ j < 458, good j) :=
  ⟨extend 457 g457.down (term (p:=3251) (t:=1602) s3251.down s1602.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g459 : PLift (∀ j < 459, good j) :=
  ⟨extend 458 g458.down (term (p:=3253) (t:=20394) s3253.down s20394.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g460 : PLift (∀ j < 460, good j) :=
  ⟨extend 459 g459.down (term (p:=3257) (t:=129582) s3257.down s129582.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g461 : PLift (∀ j < 461, good j) :=
  ⟨extend 460 g460.down (term (p:=3259) (t:=145268) s3259.down s145268.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g462 : PLift (∀ j < 462, good j) :=
  ⟨extend 461 g461.down (term (p:=3271) (t:=9420) s3271.down s9420.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g463 : PLift (∀ j < 463, good j) :=
  ⟨extend 462 g462.down (term (p:=3299) (t:=14244) s3299.down s14244.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g464 : PLift (∀ j < 464, good j) :=
  ⟨extend 463 g463.down (term (p:=3301) (t:=692) s3301.down s692.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g465 : PLift (∀ j < 465, good j) :=
  ⟨extend 464 g464.down (term (p:=3307) (t:=56822) s3307.down s56822.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g466 : PLift (∀ j < 466, good j) :=
  ⟨extend 465 g465.down (term (p:=3313) (t:=30854) s3313.down s30854.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g467 : PLift (∀ j < 467, good j) :=
  ⟨extend 466 g466.down (term (p:=3319) (t:=86162) s3319.down s86162.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g468 : PLift (∀ j < 468, good j) :=
  ⟨extend 467 g467.down (term (p:=3323) (t:=25602) s3323.down s25602.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g469 : PLift (∀ j < 469, good j) :=
  ⟨extend 468 g468.down (term (p:=3329) (t:=138518) s3329.down s138518.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g470 : PLift (∀ j < 470, good j) :=
  ⟨extend 469 g469.down (term (p:=3331) (t:=31268) s3331.down s31268.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g471 : PLift (∀ j < 471, good j) :=
  ⟨extend 470 g470.down (term (p:=3343) (t:=1280) s3343.down s1280.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g472 : PLift (∀ j < 472, good j) :=
  ⟨extend 471 g471.down (term (p:=3347) (t:=12672) s3347.down s12672.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g473 : PLift (∀ j < 473, good j) :=
  ⟨extend 472 g472.down (term (p:=3359) (t:=18914) s3359.down s18914.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g474 : PLift (∀ j < 474, good j) :=
  ⟨extend 473 g473.down (term (p:=3361) (t:=42644) s3361.down s42644.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g475 : PLift (∀ j < 475, good j) :=
  ⟨extend 474 g474.down (term (p:=3371) (t:=26634) s3371.down s26634.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g476 : PLift (∀ j < 476, good j) :=
  ⟨extend 475 g475.down (term (p:=3373) (t:=39410) s3373.down s39410.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g477 : PLift (∀ j < 477, good j) :=
  ⟨extend 476 g476.down (term (p:=3389) (t:=81084) s3389.down s81084.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g478 : PLift (∀ j < 478, good j) :=
  ⟨extend 477 g477.down (term (p:=3391) (t:=41912) s3391.down s41912.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g479 : PLift (∀ j < 479, good j) :=
  ⟨extend 478 g478.down (term (p:=3407) (t:=49958) s3407.down s49958.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g480 : PLift (∀ j < 480, good j) :=
  ⟨extend 479 g479.down (term (p:=3413) (t:=114218) s3413.down s114218.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g481 : PLift (∀ j < 481, good j) :=
  ⟨extend 480 g480.down (term (p:=3433) (t:=6984) s3433.down s6984.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g482 : PLift (∀ j < 482, good j) :=
  ⟨extend 481 g481.down (term (p:=3449) (t:=4028) s3449.down s4028.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g483 : PLift (∀ j < 483, good j) :=
  ⟨extend 482 g482.down (term (p:=3457) (t:=20720) s3457.down s20720.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g484 : PLift (∀ j < 484, good j) :=
  ⟨extend 483 g483.down (term (p:=3461) (t:=63720) s3461.down s63720.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g485 : PLift (∀ j < 485, good j) :=
  ⟨extend 484 g484.down (term (p:=3463) (t:=43992) s3463.down s43992.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g486 : PLift (∀ j < 486, good j) :=
  ⟨extend 485 g485.down (term (p:=3467) (t:=12810) s3467.down s12810.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g487 : PLift (∀ j < 487, good j) :=
  ⟨extend 486 g486.down (term (p:=3469) (t:=4350) s3469.down s4350.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g488 : PLift (∀ j < 488, good j) :=
  ⟨extend 487 g487.down (term (p:=3491) (t:=37508) s3491.down s37508.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g489 : PLift (∀ j < 489, good j) :=
  ⟨extend 488 g488.down (term (p:=3499) (t:=7370) s3499.down s7370.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g490 : PLift (∀ j < 490, good j) :=
  ⟨extend 489 g489.down (term (p:=3511) (t:=12698) s3511.down s12698.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g491 : PLift (∀ j < 491, good j) :=
  ⟨extend 490 g490.down (term (p:=3517) (t:=23228) s3517.down s23228.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g492 : PLift (∀ j < 492, good j) :=
  ⟨extend 491 g491.down (term (p:=3527) (t:=7790) s3527.down s7790.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g493 : PLift (∀ j < 493, good j) :=
  ⟨extend 492 g492.down (term (p:=3529) (t:=17240) s3529.down s17240.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g494 : PLift (∀ j < 494, good j) :=
  ⟨extend 493 g493.down (term (p:=3533) (t:=122744) s3533.down s122744.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g495 : PLift (∀ j < 495, good j) :=
  ⟨extend 494 g494.down (term (p:=3539) (t:=728) s3539.down s728.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g496 : PLift (∀ j < 496, good j) :=
  ⟨extend 495 g495.down (term (p:=3541) (t:=10614) s3541.down s10614.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g497 : PLift (∀ j < 497, good j) :=
  ⟨extend 496 g496.down (term (p:=3547) (t:=3362) s3547.down s3362.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g498 : PLift (∀ j < 498, good j) :=
  ⟨extend 497 g497.down (term (p:=3557) (t:=12714) s3557.down s12714.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g499 : PLift (∀ j < 499, good j) :=
  ⟨extend 498 g498.down (term (p:=3559) (t:=19854) s3559.down s19854.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

set_option maxRecDepth 4096 in
private def g500 : PLift (∀ j < 500, good j) :=
  ⟨extend 499 g499.down (term (p:=3571) (t:=68210) s3571.down s68210.down (rowPrime (by decide) rfl) (by decide) (by decide) (by decide))⟩

end A167790Certificate

theorem OMA.solution : OMA.R_oeis_a167790_R1.H1 := by
  intro n hn hcut
  have row := A167790Certificate.g500.down (n-1) (by omega)
  simpa only [A167790Certificate.good, Nat.sub_add_cancel hn] using row
