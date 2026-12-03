import OMAReductions.R_oeis_a317357_R1_H2_R1

/-!
# The discrepancy as a function of the exponent

Giuga's local criterion is described in Borwein, Borwein, Borwein and Girgensohn,
*Giuga's conjecture on primality*. The finite-field sum below uses Mathlib's
`FiniteField.sum_pow_units`. The block argument also occurs in the merged Agoh–Giuga reductions.
-/
open Finset

private theorem blocks (p e q : ℕ) :
    ∑ i ∈ range (q * p), (i : ZMod p) ^ e = (q : ZMod p) * ∑ i ∈ range p, (i : ZMod p) ^ e := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp [Nat.cast_add, Nat.cast_mul, add_mul]

private theorem one_block (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    ∑ i ∈ range p, (i : ZMod p) ^ e = if p - 1 ∣ e then -1 else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hr : range p = insert 0 (Ico 1 p) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ico]
    have := hp.pos
    omega
  rw [hr, sum_insert (by simp), Nat.cast_zero, zero_pow he.ne', zero_add]
  have units : (∑ v ∈ Ico 1 p, (v : ZMod p) ^ e) = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e :=
    Finset.sum_bij'
      (fun v hv => Units.mk0 (v : ZMod p) (mt (ZMod.natCast_eq_zero_iff v p).mp
        (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hv).1 (mem_Ico.mp hv).2)))
      (fun u _ => (u : ZMod p).val)
      (fun _ _ => mem_univ _)
      (fun u _ => by grind [u.ne_zero, ZMod.val_ne_zero, ZMod.val_lt])
      (fun v hv => by simp [ZMod.val_cast_of_lt (mem_Ico.mp hv).2])
      (fun u _ => Units.ext (ZMod.natCast_zmod_val _))
      (fun _ _ => rfl)
  rw [units, FiniteField.sum_pow_units, ZMod.card]

private theorem local_criterion : OMA.R_oeis_a317357_R1_H2_R1.H1 := by
  intro m e p he hp pm
  let _ : Fact p.Prime := ⟨hp⟩
  have sum : ∑ i ∈ range m, (i : ZMod p) ^ e =
      ((m / p : ℕ) : ZMod p) * (if p - 1 ∣ e then -1 else 0) := by
    have h := blocks p e (m / p)
    rwa [Nat.div_mul_cancel pm, one_block p e hp he] at h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  simp only [Nat.cast_pow, sum]
  by_cases divides : p - 1 ∣ e
  · rw [if_pos divides, and_iff_right divides, mul_neg_one, ← sub_eq_add_neg, sub_eq_zero]
    simpa [eq_comm] using (ZMod.natCast_eq_natCast_iff (m / p) 1 p)
  · simp [divides]

namespace OMA.A317357

/-- The part of m detected by the power-sum congruence at exponent e. -/
def discrepancyGcd (m e : ℕ) : ℕ := m.gcd (1 + ∑ i ∈ range m, i ^ e)

private theorem prime_dvd_discrepancy {m e p : ℕ} (he : 0 < e) (hp : p.Prime) (pm : p ∣ m) :
    p ∣ discrepancyGcd m e ↔ (p - 1) ∣ e ∧ m / p ≡ 1 [MOD p] := by
  rw [discrepancyGcd, Nat.dvd_gcd_iff, and_iff_right pm]
  exact local_criterion m e p he hp pm

/-- A repeated prime factor of m can never divide the discrepancy. -/
theorem squarefree_discrepancy (m e : ℕ) (he : 0 < e) : Squarefree (discrepancyGcd m e) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp square
  have pg := (dvd_mul_right p p).trans square
  have pm := pg.trans (Nat.gcd_dvd_left m _)
  have zero : m / p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
    ((Nat.dvd_div_iff_mul_dvd pm).mpr (square.trans (Nat.gcd_dvd_left m _)))
  have one := ((prime_dvd_discrepancy he hp pm).mp pg).2
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (one.symm.trans zero))

/-- The product formula holds even when the modulus itself is not squarefree. -/
theorem discrepancy_product (m e : ℕ) (hm : 0 < m) (he : 0 < e) :
    discrepancyGcd m e = ∏ p ∈ m.primeFactors.filter (fun p => m / p ≡ 1 [MOD p] ∧ (p - 1) ∣ e), p := by
  calc discrepancyGcd m e = ∏ p ∈ (discrepancyGcd m e).primeFactors, p :=
          (Nat.prod_primeFactors_of_squarefree (squarefree_discrepancy m e he)).symm
       _ = _ := by
          congr 1
          ext p
          have gn : discrepancyGcd m e ≠ 0 := (Nat.gcd_pos_of_pos_left _ hm).ne'
          rw [Nat.mem_primeFactors_of_ne_zero gn, mem_filter, Nat.mem_primeFactors_of_ne_zero hm.ne']
          constructor
          · rintro ⟨hp, pg⟩
            have pm := pg.trans (Nat.gcd_dvd_left m _)
            obtain ⟨ord, co⟩ := (prime_dvd_discrepancy he hp pm).mp pg
            exact ⟨⟨hp, pm⟩, co, ord⟩
          · rintro ⟨⟨hp, pm⟩, co, ord⟩
            exact ⟨hp, (prime_dvd_discrepancy he hp pm).mpr ⟨ord, co⟩⟩

/-- The least positive period of the entire gcd sequence. -/
def discrepancyPeriod (m : ℕ) : ℕ :=
  (m.primeFactors.filter (fun p => m / p ≡ 1 [MOD p])).lcm (fun p => p - 1)

theorem period_pos (m : ℕ) : 0 < discrepancyPeriod m := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro p hp
  exact (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt).ne'

theorem period_iff (m T : ℕ) (hm : 0 < m) :
    (∀ e : ℕ, 0 < e → discrepancyGcd m (e + T) = discrepancyGcd m e) ↔ discrepancyPeriod m ∣ T := by
  constructor
  · intro periodic
    apply Finset.lcm_dvd_iff.mpr
    intro p chosen
    obtain ⟨member, co⟩ := mem_filter.mp chosen
    have hp := Nat.prime_of_mem_primeFactors member
    have pm := Nat.dvd_of_mem_primeFactors member
    have pos := Nat.sub_pos_of_lt hp.one_lt
    have atOrd : p ∣ discrepancyGcd m (p - 1) := (prime_dvd_discrepancy pos hp pm).mpr ⟨dvd_rfl, co⟩
    have shifted : p ∣ discrepancyGcd m (p - 1 + T) := by rwa [periodic _ pos]
    have dvd := ((prime_dvd_discrepancy (by omega) hp pm).mp shifted).1
    exact (Nat.dvd_add_iff_right dvd_rfl).mpr dvd
  · intro period e he
    rw [discrepancy_product _ _ hm (by omega), discrepancy_product _ _ hm he]
    congr 1
    apply filter_congr
    intro p member
    by_cases co : m / p ≡ 1 [MOD p]
    · have pt := Finset.lcm_dvd_iff.mp period p (mem_filter.mpr ⟨member, co⟩)
      simp only [co, true_and]
      exact (Nat.dvd_add_iff_left pt).symm
    · simp [co]

end OMA.A317357

theorem OMA.solution : OMA.R_oeis_a317357_R1_H2_R1.H1 := local_criterion
