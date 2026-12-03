import OMAReductions.R_oeis_a067992_R2_H3_R1
import Mathlib

/-!
# Full-period and single-prime bounds on a failed descending edge
Credit: @csjune

When every prime in u divides d, the coprimality tests for du and d agree.
The interval below dv then contains v complete periods modulo d. A prime p
dividing u deletes at least a fraction 1/p of the right-hand interval,
including its initial zero. For d=6, each integer coprime to 6 can be
paired with a multiple of 3 in the same block of three consecutive integers.
-/

namespace RatioDescent

open Finset OMA.R_oeis_a067992_R2

theorem complete_periods {d u : ℕ} (hs : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ d) (v : ℕ) :
    ((range (d*v)).filter (Nat.Coprime (d*u))).card = d.totient*v := by
  have heq (j : ℕ) : Nat.Coprime (d*u) j ↔ Nat.Coprime d j := by
    rw [Nat.coprime_mul_iff_left]
    refine ⟨And.left, fun hj ↦ ⟨hj, Nat.coprime_of_dvd ?_⟩⟩
    intro p hp hpu hpj
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hs p hp hpu) hpj) hj
  have hset : (range (d*v)).filter (Nat.Coprime (d*u)) = (range (d*v)).filter (Nat.Coprime d) :=
    filter_congr fun j _ ↦ heq j
  rw [hset]
  exact below_blocks d v

/-- Exact count of numbers coprime to a prime in [0,w+1). -/
theorem prime_window {p : ℕ} (hp : p.Prime) (w : ℕ) :
    ((range (w+1)).filter (Nat.Coprime p)).card + w/p = w := by
  have heq : (range (w+1)).filter (Nat.Coprime p) =
      (Ioc 0 w).filter (fun j ↦ ¬ p ∣ j) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ioc, hp.coprime_iff_not_dvd]
    constructor
    · rintro ⟨hj, h⟩
      have hj0 : j ≠ 0 := by rintro rfl; exact h (dvd_zero p)
      exact ⟨⟨by omega, by omega⟩, h⟩
    · rintro ⟨⟨_, hj⟩, h⟩
      exact ⟨by omega, h⟩
  rw [heq, Nat.add_comm]
  simpa only [Nat.card_Ioc, Nat.sub_zero, Nat.Ioc_filter_dvd_card_eq_div] using
    (Ioc 0 w).card_filter_add_card_filter_not (fun j ↦ p ∣ j)

/-- The initial zero makes the density upper bound valid at every cutoff, not just multiples of p. -/
theorem prime_density {p u : ℕ} (hp : p.Prime) (hpu : p ∣ u) (v : ℕ) :
    p * ((range v).filter (Nat.Coprime u)).card ≤ (p-1)*v := by
  cases v with
  | zero => simp
  | succ w =>
    have sub : (range (w+1)).filter (Nat.Coprime u) ⊆ (range (w+1)).filter (Nat.Coprime p) :=
      fun j hj ↦ mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.coprime_dvd_left hpu⟩
    refine (Nat.mul_le_mul_left p (card_le_card sub)).trans ?_
    have hc := congrArg (fun z : ℕ ↦ p*z) (prime_window hp w)
    simp only [Nat.mul_add] at hc
    have hr := Nat.mod_lt w hp.pos
    have hdiv := Nat.mod_add_div w p
    have hstep : (p-1)*(w+1) + (w+1) = p*w + p := by
      calc
        _ = (p-1+1)*(w+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hp.one_le, Nat.mul_add, Nat.mul_one]
    omega

theorem totient_restriction {d u v : ℕ}
    (hs : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ d)
    (h : ((range (d*v)).filter (Nat.Coprime (d*u))).card <
      4 * ((range v).filter (Nat.Coprime u)).card) : d.totient < 4 := by
  rw [complete_periods hs] at h
  have hle : ((range v).filter (Nat.Coprime u)).card ≤ v :=
    ((range v).card_filter_le _).trans_eq (card_range _)
  exact Nat.lt_of_mul_lt_mul_right (h.trans_le (Nat.mul_le_mul_left 4 hle))

theorem weighted_restriction {d u v p : ℕ} (hp : p.Prime) (hpu : p ∣ u)
    (hs : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ d)
    (h : ((range (d*v)).filter (Nat.Coprime (d*u))).card <
      4 * ((range v).filter (Nat.Coprime u)).card) : p*d.totient < 4*(p-1) := by
  rw [complete_periods hs] at h
  have hl := Nat.mul_lt_mul_of_pos_left h hp.pos
  have hr := Nat.mul_le_mul_left 4 (prime_density hp hpu v)
  apply Nat.lt_of_mul_lt_mul_right
  calc
    (p*d.totient)*v = p*(d.totient*v) := Nat.mul_assoc _ _ _
    _ < p*(4*((range v).filter (Nat.Coprime u)).card) := hl
    _ = 4*(p*((range v).filter (Nat.Coprime u)).card) := Nat.mul_left_comm _ _ _
    _ ≤ 4*((p-1)*v) := hr
    _ = (4*(p-1))*v := (Nat.mul_assoc _ _ _).symm

theorem coarse_gcd {d u v : ℕ} (hd : 1 < d) (hu : 1 < u)
    (hs : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ d)
    (h : ((range (d*v)).filter (Nat.Coprime (d*u))).card <
      4 * ((range v).filter (Nat.Coprime u)).card) :
    d = 2 ∨ d = 3 ∨ (d = 6 ∧ ¬ 2 ∣ u) := by
  have hphi := totient_restriction hs h
  have hd18 := small_totient_bound d (by omega) (lt_trans hphi (by decide))
  have cert : ∀ i : Fin 19, 1 < i.val → i.val.totient < 4 →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 6 := by decide
  have even_case (he : 2 ∣ u) : d.totient < 2 := by
    have hl := weighted_restriction Nat.prime_two he hs h
    omega
  rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 from cert ⟨d, by omega⟩ hd hphi) with h2|h3|h4|h6
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)
  · subst d
    have hp := Nat.minFac_prime (by omega : u ≠ 1)
    have hp2 : u.minFac ∣ 2 := hp.dvd_of_dvd_pow
      (show u.minFac ∣ 2^2 from hs _ hp (Nat.minFac_dvd u))
    have htwo := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    have he : 2 ∣ u := htwo ▸ Nat.minFac_dvd u
    have hbad := even_case he
    exact False.elim ((by decide : ¬ (4:ℕ).totient < 2) hbad)
  · refine Or.inr (Or.inr ⟨h6, ?_⟩)
    intro he
    have hbad := even_case he
    subst d
    exact (by decide : ¬ (6:ℕ).totient < 2) hbad

/-- Each block of three successive integers starting at a multiple of three
contains at most one integer coprime to six. Match it to the block's initial multiple. -/
theorem three_six_windows (v : ℕ) :
    ((range v).filter (Nat.Coprime 3)).card + ((range v).filter (Nat.Coprime 6)).card ≤ v := by
  have units (j : ℕ) (hj : j ∈ (range v).filter (Nat.Coprime 6)) : ¬2 ∣ j ∧ ¬3 ∣ j := by
    have hc := (mem_filter.mp hj).2
    exact ⟨Nat.prime_two.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (by decide : 2 ∣ 6)),
      Nat.prime_three.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (by decide : 3 ∣ 6))⟩
  have hmap : ((range v).filter (Nat.Coprime 6)).card ≤
      ((range v).filter (fun j ↦ 3 ∣ j)).card := by
    apply card_le_card_of_injOn (fun j ↦ 3*(j/3))
    · intro j hj
      have hjv := mem_range.mp (mem_filter.mp hj).1
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.mul_div_le j 3) hjv), dvd_mul_right _ _⟩
    · intro i hi j hj he
      change 3*(i/3) = 3*(j/3) at he
      obtain ⟨hi2, hi3⟩ := units i hi
      obtain ⟨hj2, hj3⟩ := units j hj
      omega
  have hpart := (range v).card_filter_add_card_filter_not (Nat.Coprime 3)
  have hcomp : (range v).filter (fun j ↦ ¬ Nat.Coprime 3 j) = (range v).filter (fun j ↦ 3 ∣ j) :=
    filter_congr fun j _ ↦ by simp [Nat.prime_three.coprime_iff_not_dvd]
  rw [hcomp, card_range] at hpart
  omega

theorem small_gcd : OMA.R_oeis_a067992_R2_H3_R1.H1 := by
  intro d u v hd hu _ hs hsharp
  have mono {a b : ℕ} (hab : a ∣ b) :
      ((range v).filter (Nat.Coprime b)).card ≤ ((range v).filter (Nat.Coprime a)).card :=
    card_le_card fun _ hj ↦ mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.coprime_dvd_left hab⟩
  have hsmall := mono (show u ∣ d*u from dvd_mul_left _ _)
  have hcoarse : ((range (d*v)).filter (Nat.Coprime (d*u))).card <
      4 * ((range v).filter (Nat.Coprime u)).card := by omega
  rcases coarse_gcd hd hu hs hcoarse with h2 | h3 | ⟨rfl, hodd⟩
  · exact Or.inl h2
  · exact Or.inr h3
  · have hp := Nat.minFac_prime (by omega : u ≠ 1)
    have hp6 : u.minFac ∣ 2*3 := hs _ hp (Nat.minFac_dvd u)
    have h3u : 3 ∣ u := by
      rcases hp.dvd_mul.mp hp6 with h2 | h3
      · exact (hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2 ▸ Nat.minFac_dvd u)).elim
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3 ▸ Nat.minFac_dvd u
    have hboth := (Nat.add_le_add (mono h3u) (mono (show 6 ∣ 6*u from dvd_mul_right _ _))).trans
      (three_six_windows v)
    rw [complete_periods hs, show (6 : ℕ).totient = 2 by decide] at hsharp
    omega

/-- A statement about the original endpoints, without either of the open hypotheses. -/
theorem retained_prime_divisors {a : ℕ → ℕ} {n : ℕ}
    (g : a 0 = 1 ∧ ∀ i, 0 < i → 0 < a i ∧ OMA.S_oeis_a067992.Admissible a i (a i) ∧
      ∀ m, 0 < m → m < a i → ¬ OMA.S_oeis_a067992.Admissible a i m)
    (hprim : ∀ i, 0 < i → i ≤ n → Nat.Coprime (a i) (a (i-1)))
    (hdown : a (n+1) < a n) (hbad : ¬ Nat.Coprime (a n) (a (n+1)))
    (hs : ∀ p : ℕ, p.Prime → p ∣ a n → p ∣ a (n+1)) :
    ∃ p k : ℕ, (p = 2 ∨ p = 3) ∧ 0 < k ∧ a n = p^(k+1) ∧ (a n).gcd (a (n+1)) = p := by
  let d := (a n).gcd (a (n+1))
  let u := a n / d
  let v := a (n+1) / d
  have hx : a n = d*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hy : a (n+1) = d*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hv : 0 < v := Nat.pos_of_mul_pos_left (hy ▸ positive g (n+1))
  have hvu : v < u := Nat.lt_of_mul_lt_mul_left (show d*v < d*u by simpa only [← hx, ← hy] using hdown)
  have hu : 1 < u := lt_of_le_of_lt (Nat.succ_le_of_lt hv) hvu
  have hd : 1 < d := by
    have hpos := Nat.gcd_pos_of_pos_right (a n) (positive g (n+1))
    change 0 < d at hpos
    change d ≠ 1 at hbad
    omega
  have support (q : ℕ) (hq : q.Prime) (hqu : q ∣ u) : q ∣ d := by
    have hqx : q ∣ a n := hx ▸ dvd_mul_of_dvd_right hqu d
    exact Nat.dvd_gcd hqx (hs q hq hqx)
  obtain ⟨hp, k, hk⟩ := OMA.R_oeis_a067992_R2_H3_R1.retained_cofactor
    small_gcd g hprim hd hu hv hx hy support
  refine ⟨d, k, hp, ?_, hx.trans ((congrArg (d * ·) hk).trans (pow_succ' d k).symm), rfl⟩
  by_contra! hz
  have hk0 : k = 0 := by omega
  simp [hk0] at hk
  omega

end RatioDescent

theorem OMA.solution : OMA.R_oeis_a067992_R2_H3_R1.H1 := RatioDescent.small_gcd
