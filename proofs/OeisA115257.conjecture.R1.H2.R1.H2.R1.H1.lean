import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Proof of OeisA115257.conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @jknollm

/-!
# Cubic factors of the second A115257 polynomial

A weighted 2-adic valuation leaves two residue classes for the degree.
The reciprocal root annulus bounds the integral coefficients of a
potential cubic. The unique negative root moves strictly with the
degree. Above degree 8195, adjacent root brackets pass over every
possible integer coefficient crossing. At lower degrees, exact dyadic
signs and floor sums check the finite list.

The integer factorization, Dumas and root-annulus lemmas are adapted
from the merged parent reduction by @Progren (#43275).
-/

namespace OMA.A115257Cubic.ParentLemmas

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

/- ### Part 1: Integer polynomial coefficients and 2-adic valuations -/

lemma cQ_pos (k : ℕ) : 0 < (Nat.centralBinom k) ^ 2 / (k + 1) := by
  simpa using A115257Power.aN_pos true k

lemma cQ_ne_zero (k : ℕ) : (Nat.centralBinom k) ^ 2 / (k + 1) ≠ 0 :=
  (cQ_pos k).ne'

lemma cQ_cast_rat (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℚ) =
      (Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) := by
  simpa using A115257Power.aN_cast true k

lemma cQ_cast_real (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) =
      (Nat.centralBinom k : ℝ) ^ 2 / ((k : ℝ) + 1) := by
  have hq := cQ_cast_rat k
  have hr := congrArg (Rat.cast (K := ℝ)) hq
  simpa using hr

lemma polyQZ_coeff (n i : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).coeff i =
      if i ≤ n then (((Nat.centralBinom i) ^ 2 / (i + 1) : ℕ) : ℤ) else 0 := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

lemma polyQZ_map (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).map (Int.castRingHom ℚ) =
      polyQ n := by
  ext i
  rw [coeff_map, polyQZ_coeff]
  have hq := coeff_family true n i
  simp only [↓reduceIte] at hq
  rw [hq]
  split_ifs
  · exact (Int.cast_natCast _).trans (cQ_cast_rat i)
  · simp

lemma polyQZ_natDegree (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [polyQZ_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [polyQZ_coeff, if_pos le_rfl]
    exact_mod_cast cQ_ne_zero n

lemma polyQZ_ne_zero (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  rw [polyQZ_coeff, if_pos (Nat.zero_le n), coeff_zero] at this
  norm_num [Nat.centralBinom] at this

lemma polyQ_natDegree (n : ℕ) : (polyQ n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have hq := coeff_family true n i
    simp only [↓reduceIte] at hq
    rw [hq, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    exact coeff_top true n

lemma v2_cQ (k : ℕ) :
    ((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 =
      2 * (Nat.digits 2 k).sum - (k + 1).factorization 2 := by
  have h := A115257Power.aN_val true k
  simp only [↓reduceIte] at h
  rw [← A115257Valuation.central_val]
  exact h
/- ### Part 2: Elementary 2-adic Weighted Valuation (Dumas Lemma) on `ℤ[X]` -/

private lemma v2Z_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).natAbs.factorization 2 = a.natAbs.factorization 2 + b.natAbs.factorization 2 := by
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb),
    Finsupp.coe_add, Pi.add_apply]

private lemma pow_two_dvd_iff_le_v2Z {a : ℤ} (ha : a ≠ 0) (k : ℕ) :
    (2 : ℤ) ^ k ∣ a ↔ k ≤ a.natAbs.factorization 2 := by
  rw [← Int.natAbs_dvd_natAbs]
  have h2 : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by norm_cast
  rw [h2]
  exact Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)

private lemma v2Z_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℤ) (k : ℕ)
    (hsum : ∑ x ∈ s, f x ≠ 0)
    (hf : ∀ x ∈ s, f x ≠ 0 → k ≤ (f x).natAbs.factorization 2) :
    k ≤ (∑ x ∈ s, f x).natAbs.factorization 2 := by
  rw [← pow_two_dvd_iff_le_v2Z hsum]
  apply Finset.dvd_sum
  intro x hx
  by_cases h0 : f x = 0
  · rw [h0]; exact dvd_zero _
  · exact (pow_two_dvd_iff_le_v2Z h0 k).2 (hf x hx h0)

private lemma v2Z_sum_eq_unique {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (x₀ : ι)
    (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ ≠ 0)
    (hgt : ∀ x ∈ s, x ≠ x₀ → f x ≠ 0 →
      (f x₀).natAbs.factorization 2 < (f x).natAbs.factorization 2) :
    ∑ x ∈ s, f x ≠ 0 ∧ (∑ x ∈ s, f x).natAbs.factorization 2 = (f x₀).natAbs.factorization 2 := by
  set v := (f x₀).natAbs.factorization 2
  have hrest_dvd : (2 : ℤ) ^ (v + 1) ∣ ∑ x ∈ s.erase x₀, f x := by
    apply Finset.dvd_sum
    intro x hx
    have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
    have hxs : x ∈ s := Finset.mem_of_mem_erase hx
    by_cases h0 : f x = 0
    · rw [h0]; exact dvd_zero _
    · exact (pow_two_dvd_iff_le_v2Z h0 (v + 1)).2 (hgt x hxs hne h0)
  have hsplit : ∑ x ∈ s, f x = f x₀ + ∑ x ∈ s.erase x₀, f x :=
    (Finset.add_sum_erase s f hx₀).symm
  have hndv : ¬ (2 : ℤ) ^ (v + 1) ∣ ∑ x ∈ s, f x := by
    rw [hsplit]
    intro h
    have hx0_dvd : (2 : ℤ) ^ (v + 1) ∣ f x₀ := (dvd_add_left hrest_dvd).1 h
    have := (pow_two_dvd_iff_le_v2Z hfx₀ (v + 1)).1 hx0_dvd
    omega
  have hne : ∑ x ∈ s, f x ≠ 0 := by
    intro h0; exact hndv (h0 ▸ dvd_zero _)
  refine ⟨hne, ?_⟩
  have hge : v ≤ (∑ x ∈ s, f x).natAbs.factorization 2 := by
    apply v2Z_sum_ge s f v hne
    intro x hx hfx
    by_cases h : x = x₀
    · rw [h]
    · exact le_of_lt (hgt x hx h hfx)
  have hlt : ¬ v + 1 ≤ (∑ x ∈ s, f x).natAbs.factorization 2 := fun h =>
    hndv ((pow_two_dvd_iff_le_v2Z hne (v + 1)).2 h)
  omega

/-- Elementary 2-adic Dumas factorization lemma in `ℤ[X]`:
    if `A * B` achieves minimum slope-`(p, q)` weight `m` with extremal indices `L` and `R`,
    then `A` and `B` inherit additive minimal weights and extremal indices whose spans are divisible by `q`. -/
lemma dumas_factor_bounds {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    {A B : ℤ[X]} (hA : A ≠ 0) (hB : B ≠ 0) {m : ℤ} {L R : ℕ}
    (hge : ∀ k, (A * B).coeff k ≠ 0 →
      m ≤ (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (p : ℤ) * (k : ℤ))
    (hL_nz : (A * B).coeff L ≠ 0)
    (hL_eq : (q : ℤ) * (((A * B).coeff L).natAbs.factorization 2 : ℤ) - (p : ℤ) * (L : ℤ) = m)
    (hL_min : ∀ k < L, (A * B).coeff k ≠ 0 →
      m < (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (p : ℤ) * (k : ℤ))
    (hR_nz : (A * B).coeff R ≠ 0)
    (hR_eq : (q : ℤ) * (((A * B).coeff R).natAbs.factorization 2 : ℤ) - (p : ℤ) * (R : ℤ) = m)
    (hR_max : ∀ k, R < k → (A * B).coeff k ≠ 0 →
      m < (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (p : ℤ) * (k : ℤ)) :
    ∃ (mA mB : ℤ) (LA RA LB RB : ℕ),
      mA + mB = m ∧ LA + LB = L ∧ RA + RB = R ∧
      LA ≤ RA ∧ RA ≤ A.natDegree ∧ LB ≤ RB ∧ RB ≤ B.natDegree ∧
      q ∣ (RA - LA) ∧ q ∣ (RB - LB) ∧
      (∀ i, A.coeff i ≠ 0 →
        mA ≤ (q : ℤ) * ((A.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * (i : ℤ)) ∧
      (∀ i, B.coeff i ≠ 0 →
        mB ≤ (q : ℤ) * ((B.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * (i : ℤ)) ∧
      (A.coeff LA ≠ 0 ∧ (q : ℤ) * ((A.coeff LA).natAbs.factorization 2 : ℤ) - (p : ℤ) * (LA : ℤ) = mA) ∧
      (A.coeff RA ≠ 0 ∧ (q : ℤ) * ((A.coeff RA).natAbs.factorization 2 : ℤ) - (p : ℤ) * (RA : ℤ) = mA) ∧
      (B.coeff LB ≠ 0 ∧ (q : ℤ) * ((B.coeff LB).natAbs.factorization 2 : ℤ) - (p : ℤ) * (LB : ℤ) = mB) ∧
      (B.coeff RB ≠ 0 ∧ (q : ℤ) * ((B.coeff RB).natAbs.factorization 2 : ℤ) - (p : ℤ) * (RB : ℤ) = mB) ∧
      (∀ i < LA, A.coeff i ≠ 0 → mA < (q : ℤ) * ((A.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * i) ∧
      (∀ i, RA < i → A.coeff i ≠ 0 → mA < (q : ℤ) * ((A.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * i) := by
  let wt (P : ℤ[X]) (i : ℕ) : ℤ :=
    (q : ℤ) * ((P.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * (i : ℤ)
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  -- Extract extremal data for A and B
  let mA : ℤ := (A.support.image (wt A)).min' (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hA))
  let mB : ℤ := (B.support.image (wt B)).min' (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hB))
  have hmA_le : ∀ i, A.coeff i ≠ 0 → mA ≤ wt A i := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hi))
  have hmB_le : ∀ i, B.coeff i ≠ 0 → mB ≤ wt B i := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hi))
  let SA : Finset ℕ := A.support.filter (fun i => wt A i = mA)
  let SB : Finset ℕ := B.support.filter (fun i => wt B i = mB)
  have hSA : SA.Nonempty := by
    have hmem := Finset.min'_mem (A.support.image (wt A))
      (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hA))
    obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩⟩
  have hSB : SB.Nonempty := by
    have hmem := Finset.min'_mem (B.support.image (wt B))
      (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hB))
    obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩⟩
  let LA : ℕ := SA.min' hSA
  let RA : ℕ := SA.max' hSA
  let LB : ℕ := SB.min' hSB
  let RB : ℕ := SB.max' hSB
  have hLA_mem := Finset.mem_filter.mp (Finset.min'_mem SA hSA)
  have hRA_mem := Finset.mem_filter.mp (Finset.max'_mem SA hSA)
  have hLB_mem := Finset.mem_filter.mp (Finset.min'_mem SB hSB)
  have hRB_mem := Finset.mem_filter.mp (Finset.max'_mem SB hSB)
  have hLA_nz : A.coeff LA ≠ 0 := Polynomial.mem_support_iff.mp hLA_mem.1
  have hRA_nz : A.coeff RA ≠ 0 := Polynomial.mem_support_iff.mp hRA_mem.1
  have hLB_nz : B.coeff LB ≠ 0 := Polynomial.mem_support_iff.mp hLB_mem.1
  have hRB_nz : B.coeff RB ≠ 0 := Polynomial.mem_support_iff.mp hRB_mem.1
  have hLA_lt : ∀ i < LA, A.coeff i ≠ 0 → mA < wt A i := by
    intro i hi hnz
    have hle := hmA_le i hnz
    by_contra! hge'
    have hmem : i ∈ SA := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.min'_le SA i hmem
    omega
  have hLB_lt : ∀ i < LB, B.coeff i ≠ 0 → mB < wt B i := by
    intro i hi hnz
    have hle := hmB_le i hnz
    by_contra! hge'
    have hmem : i ∈ SB := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.min'_le SB i hmem
    omega
  have hRA_gt : ∀ i, RA < i → A.coeff i ≠ 0 → mA < wt A i := by
    intro i hi hnz
    have hle := hmA_le i hnz
    by_contra! hge'
    have hmem : i ∈ SA := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.le_max' SA i hmem
    omega
  have hRB_gt : ∀ i, RB < i → B.coeff i ≠ 0 → mB < wt B i := by
    intro i hi hnz
    have hle := hmB_le i hnz
    by_contra! hge'
    have hmem : i ∈ SB := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.le_max' SB i hmem
    omega
  -- Helper: coeff_mul as sum over Finset.range (k + 1)
  have hcoeff_mul : ∀ k, (A * B).coeff k = ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) := by
    intro k
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- Helper: lower bound on wt (A * B) k
  have hAB_ge : ∀ k, (A * B).coeff k ≠ 0 → mA + mB ≤ wt (A * B) k := by
    intro k hk
    have hsum : ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) ≠ 0 := by
      rwa [← hcoeff_mul k]
    let S := (Finset.range (k + 1)).filter (fun i => A.coeff i * B.coeff (k - i) ≠ 0)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hnz
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz⟩
      rw [h] at this; exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S
      (fun i => (A.coeff i * B.coeff (k - i)).natAbs.factorization 2) hS
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hi₀_nz := (Finset.mem_filter.mp hi₀).2
    have ha := left_ne_zero_of_mul hi₀_nz
    have hb := right_ne_zero_of_mul hi₀_nz
    have hmin_le : (A.coeff i₀ * B.coeff (k - i₀)).natAbs.factorization 2 ≤
        ((A * B).coeff k).natAbs.factorization 2 := by
      rw [hcoeff_mul k]
      apply v2Z_sum_ge _ _ _ hsum
      intro i hi hnz
      exact hi₀min i (Finset.mem_filter.mpr ⟨hi, hnz⟩)
    rw [v2Z_mul ha hb] at hmin_le
    have h1 := hmA_le i₀ ha
    have h2 := hmB_le (k - i₀) hb
    have hkZ : (i₀ : ℤ) + ((k - i₀ : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi₀_le
    have hleZ : (((A.coeff i₀).natAbs.factorization 2 + (B.coeff (k - i₀)).natAbs.factorization 2 : ℕ) : ℤ) ≤
        (((A * B).coeff k).natAbs.factorization 2 : ℤ) := by exact_mod_cast hmin_le
    dsimp [wt] at h1 h2 ⊢
    push_cast at hleZ
    nlinarith only [hqZ, h1, h2, hleZ, hkZ]
  -- At k = LA + LB, unique minimal term is i = LA
  have hL_prod : (A * B).coeff (LA + LB) ≠ 0 ∧ wt (A * B) (LA + LB) = mA + mB := by
    have hu := v2Z_sum_eq_unique (Finset.range (LA + LB + 1))
      (fun i => A.coeff i * B.coeff (LA + LB - i)) LA
      (Finset.mem_range.mpr (by omega)) (by rw [Nat.add_sub_cancel_left]; exact mul_ne_zero hLA_nz hLB_nz) (by
        intro i hi hne hnz
        have hile : i ≤ LA + LB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have ha := left_ne_zero_of_mul hnz
        have hb := right_ne_zero_of_mul hnz
        have hlt_or : i < LA ∨ LA + LB - i < LB := by omega
        have hsum_wt : mA + mB < wt A i + wt B (LA + LB - i) := by
          rcases hlt_or with h | h
          · exact add_lt_add_of_lt_of_le (hLA_lt i h ha) (hmB_le (LA + LB - i) hb)
          · exact add_lt_add_of_le_of_lt (hmA_le i ha) (hLB_lt (LA + LB - i) h hb)
        have h0_wt : wt A LA + wt B LB = mA + mB := by rw [hLA_mem.2, hLB_mem.2]
        rw [Nat.add_sub_cancel_left, v2Z_mul hLA_nz hLB_nz, v2Z_mul ha hb]
        dsimp [wt] at hsum_wt h0_wt
        have hsumZ : (i : ℤ) + ((LA + LB - i : ℕ) : ℤ) = (LA : ℤ) + (LB : ℤ) := by
          exact_mod_cast Nat.add_sub_of_le hile
        have hp_eq : (p : ℤ) * (i : ℤ) + (p : ℤ) * ((LA + LB - i : ℕ) : ℤ) =
            (p : ℤ) * (LA : ℤ) + (p : ℤ) * (LB : ℤ) := by
          rw [← mul_add, hsumZ, mul_add]
        have hqlt : (q : ℤ) * (((A.coeff LA).natAbs.factorization 2 + (B.coeff LB).natAbs.factorization 2 : ℕ) : ℤ) <
            (q : ℤ) * (((A.coeff i).natAbs.factorization 2 + (B.coeff (LA + LB - i)).natAbs.factorization 2 : ℕ) : ℤ) := by
          push_cast; rw [mul_add, mul_add]; linarith
        exact_mod_cast lt_of_mul_lt_mul_left hqlt hqZ.le)
    rw [← hcoeff_mul (LA + LB), Nat.add_sub_cancel_left] at hu
    refine ⟨hu.1, ?_⟩
    dsimp [wt]
    rw [hu.2, v2Z_mul hLA_nz hLB_nz]
    have h0_wt : wt A LA + wt B LB = mA + mB := by rw [hLA_mem.2, hLB_mem.2]
    dsimp [wt] at h0_wt
    push_cast
    linarith
  -- At k = RA + RB, unique minimal term is i = RA
  have hR_prod : (A * B).coeff (RA + RB) ≠ 0 ∧ wt (A * B) (RA + RB) = mA + mB := by
    have hu := v2Z_sum_eq_unique (Finset.range (RA + RB + 1))
      (fun i => A.coeff i * B.coeff (RA + RB - i)) RA
      (Finset.mem_range.mpr (by omega)) (by rw [Nat.add_sub_cancel_left]; exact mul_ne_zero hRA_nz hRB_nz) (by
        intro i hi hne hnz
        have hile : i ≤ RA + RB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have ha := left_ne_zero_of_mul hnz
        have hb := right_ne_zero_of_mul hnz
        have hgt_or : RA < i ∨ RB < RA + RB - i := by omega
        have hsum_wt : mA + mB < wt A i + wt B (RA + RB - i) := by
          rcases hgt_or with h | h
          · exact add_lt_add_of_lt_of_le (hRA_gt i h ha) (hmB_le (RA + RB - i) hb)
          · exact add_lt_add_of_le_of_lt (hmA_le i ha) (hRB_gt (RA + RB - i) h hb)
        have h0_wt : wt A RA + wt B RB = mA + mB := by rw [hRA_mem.2, hRB_mem.2]
        rw [Nat.add_sub_cancel_left, v2Z_mul hRA_nz hRB_nz, v2Z_mul ha hb]
        dsimp [wt] at hsum_wt h0_wt
        have hsumZ : (i : ℤ) + ((RA + RB - i : ℕ) : ℤ) = (RA : ℤ) + (RB : ℤ) := by
          exact_mod_cast Nat.add_sub_of_le hile
        have hp_eq : (p : ℤ) * (i : ℤ) + (p : ℤ) * ((RA + RB - i : ℕ) : ℤ) =
            (p : ℤ) * (RA : ℤ) + (p : ℤ) * (RB : ℤ) := by
          rw [← mul_add, hsumZ, mul_add]
        have hqlt : (q : ℤ) * (((A.coeff RA).natAbs.factorization 2 + (B.coeff RB).natAbs.factorization 2 : ℕ) : ℤ) <
            (q : ℤ) * (((A.coeff i).natAbs.factorization 2 + (B.coeff (RA + RB - i)).natAbs.factorization 2 : ℕ) : ℤ) := by
          push_cast; rw [mul_add, mul_add]; linarith
        exact_mod_cast lt_of_mul_lt_mul_left hqlt hqZ.le)
    rw [← hcoeff_mul (RA + RB), Nat.add_sub_cancel_left] at hu
    refine ⟨hu.1, ?_⟩
    dsimp [wt]
    rw [hu.2, v2Z_mul hRA_nz hRB_nz]
    have h0_wt : wt A RA + wt B RB = mA + mB := by rw [hRA_mem.2, hRB_mem.2]
    dsimp [wt] at h0_wt
    push_cast
    linarith
  -- Strict inequality for k < LA + LB
  have hlt_L : ∀ k < LA + LB, (A * B).coeff k ≠ 0 → mA + mB < wt (A * B) k := by
    intro k hk hnz
    have hsum : ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) ≠ 0 := by
      rwa [← hcoeff_mul k]
    let S := (Finset.range (k + 1)).filter (fun i => A.coeff i * B.coeff (k - i) ≠ 0)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hnz'
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz'⟩
      rw [h] at this; exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S
      (fun i => (A.coeff i * B.coeff (k - i)).natAbs.factorization 2) hS
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hi₀_nz := (Finset.mem_filter.mp hi₀).2
    have ha := left_ne_zero_of_mul hi₀_nz
    have hb := right_ne_zero_of_mul hi₀_nz
    have hmin_le : (A.coeff i₀ * B.coeff (k - i₀)).natAbs.factorization 2 ≤
        ((A * B).coeff k).natAbs.factorization 2 := by
      rw [hcoeff_mul k]
      apply v2Z_sum_ge _ _ _ hsum
      intro i hi hnz'
      exact hi₀min i (Finset.mem_filter.mpr ⟨hi, hnz'⟩)
    have hlt_or : i₀ < LA ∨ k - i₀ < LB := by omega
    have hsum_wt : mA + mB < wt A i₀ + wt B (k - i₀) := by
      rcases hlt_or with h | h
      · exact add_lt_add_of_lt_of_le (hLA_lt i₀ h ha) (hmB_le (k - i₀) hb)
      · exact add_lt_add_of_le_of_lt (hmA_le i₀ ha) (hLB_lt (k - i₀) h hb)
    rw [v2Z_mul ha hb] at hmin_le
    have hleZ : (((A.coeff i₀).natAbs.factorization 2 + (B.coeff (k - i₀)).natAbs.factorization 2 : ℕ) : ℤ) ≤
        (((A * B).coeff k).natAbs.factorization 2 : ℤ) := by exact_mod_cast hmin_le
    have hkZ : (i₀ : ℤ) + ((k - i₀ : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi₀_le
    dsimp [wt] at hsum_wt ⊢
    push_cast at hleZ
    nlinarith only [hqZ, hsum_wt, hleZ, hkZ]
  -- Strict inequality for k > RA + RB
  have hgt_R : ∀ k, RA + RB < k → (A * B).coeff k ≠ 0 → mA + mB < wt (A * B) k := by
    intro k hk hnz
    have hsum : ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) ≠ 0 := by
      rwa [← hcoeff_mul k]
    let S := (Finset.range (k + 1)).filter (fun i => A.coeff i * B.coeff (k - i) ≠ 0)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hnz'
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz'⟩
      rw [h] at this; exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S
      (fun i => (A.coeff i * B.coeff (k - i)).natAbs.factorization 2) hS
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hi₀_nz := (Finset.mem_filter.mp hi₀).2
    have ha := left_ne_zero_of_mul hi₀_nz
    have hb := right_ne_zero_of_mul hi₀_nz
    have hmin_le : (A.coeff i₀ * B.coeff (k - i₀)).natAbs.factorization 2 ≤
        ((A * B).coeff k).natAbs.factorization 2 := by
      rw [hcoeff_mul k]
      apply v2Z_sum_ge _ _ _ hsum
      intro i hi hnz'
      exact hi₀min i (Finset.mem_filter.mpr ⟨hi, hnz'⟩)
    have hgt_or : RA < i₀ ∨ RB < k - i₀ := by omega
    have hsum_wt : mA + mB < wt A i₀ + wt B (k - i₀) := by
      rcases hgt_or with h | h
      · exact add_lt_add_of_lt_of_le (hRA_gt i₀ h ha) (hmB_le (k - i₀) hb)
      · exact add_lt_add_of_le_of_lt (hmA_le i₀ ha) (hRB_gt (k - i₀) h hb)
    rw [v2Z_mul ha hb] at hmin_le
    have hleZ : (((A.coeff i₀).natAbs.factorization 2 + (B.coeff (k - i₀)).natAbs.factorization 2 : ℕ) : ℤ) ≤
        (((A * B).coeff k).natAbs.factorization 2 : ℤ) := by exact_mod_cast hmin_le
    have hkZ : (i₀ : ℤ) + ((k - i₀ : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi₀_le
    dsimp [wt] at hsum_wt ⊢
    push_cast at hleZ
    nlinarith only [hqZ, hsum_wt, hleZ, hkZ]
  -- Deduce mA + mB = m, LA + LB = L, RA + RB = R
  have hm_eq : mA + mB = m := by
    have h1 : m ≤ mA + mB := by rw [← hL_prod.2]; exact hge _ hL_prod.1
    have h2 : mA + mB ≤ m := by rw [← hL_eq]; exact hAB_ge L hL_nz
    linarith
  have hL_eq_idx : LA + LB = L := by
    rcases lt_trichotomy (LA + LB) L with h | h | h
    · exfalso; linarith [hL_min (LA + LB) h hL_prod.1, hL_prod.2, hm_eq]
    · exact h
    · exfalso; linarith [hlt_L L h hL_nz, hL_eq, hm_eq]
  have hR_eq_idx : RA + RB = R := by
    rcases lt_trichotomy (RA + RB) R with h | h | h
    · exfalso; linarith [hgt_R R h hR_nz, hR_eq, hm_eq]
    · exact h
    · exfalso; linarith [hR_max (RA + RB) h hR_prod.1, hR_prod.2, hm_eq]
  have hLA_le_RA : LA ≤ RA := Finset.min'_le SA RA (Finset.max'_mem SA hSA)
  have hLB_le_RB : LB ≤ RB := Finset.min'_le SB RB (Finset.max'_mem SB hSB)
  have hRA_le_deg : RA ≤ A.natDegree := Polynomial.le_natDegree_of_mem_supp RA hRA_mem.1
  have hRB_le_deg : RB ≤ B.natDegree := Polynomial.le_natDegree_of_mem_supp RB hRB_mem.1
  have hdvdA : q ∣ (RA - LA) := by
    have h1 := hLA_mem.2; have h2 := hRA_mem.2
    dsimp [wt] at h1 h2
    have heq : ((p * (RA - LA) : ℕ) : ℤ) =
        (q : ℤ) * (((A.coeff RA).natAbs.factorization 2 : ℤ) - ((A.coeff LA).natAbs.factorization 2 : ℤ)) := by
      push_cast [Nat.cast_sub hLA_le_RA]; linarith
    have hdvd : q ∣ p * (RA - LA) := Int.natCast_dvd_natCast.mp ⟨_, heq⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  have hdvdB : q ∣ (RB - LB) := by
    have h1 := hLB_mem.2; have h2 := hRB_mem.2
    dsimp [wt] at h1 h2
    have heq : ((p * (RB - LB) : ℕ) : ℤ) =
        (q : ℤ) * (((B.coeff RB).natAbs.factorization 2 : ℤ) - ((B.coeff LB).natAbs.factorization 2 : ℤ)) := by
      push_cast [Nat.cast_sub hLB_le_RB]; linarith
    have hdvd : q ∣ p * (RB - LB) := Int.natCast_dvd_natCast.mp ⟨_, heq⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  exact ⟨mA, mB, LA, RA, LB, RB, hm_eq, hL_eq_idx, hR_eq_idx, hLA_le_RA, hRA_le_deg,
    hLB_le_RB, hRB_le_deg, hdvdA, hdvdB, hmA_le, hmB_le,
    ⟨hLA_nz, hLA_mem.2⟩, ⟨hRA_nz, hRA_mem.2⟩, ⟨hLB_nz, hLB_mem.2⟩, ⟨hRB_nz, hRB_mem.2⟩, hLA_lt, hRA_gt⟩

/- ### Part 3: Gauss Lemma Bridge (`ℚ[X]` monic divisor → `ℤ[X]` factor pair) -/

private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (h0 : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have htd : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero]
  ext i
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_reverse]
  by_cases hi : i ≤ f.natDegree
  · rw [revAt_le hi, revAt_le (by omega), show f.natDegree - (f.natDegree - i) = i by omega]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hi), revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]

private lemma rat_to_int_prim (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ (P : ℤ[X]) (c : ℚ), P.IsPrimitive ∧ c ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C c * p := by
  classical
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let P₀ : ℤ[X] := ∑ i ∈ p.support,
    C ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hP₀_map : P₀.map (Int.castRingHom ℚ) = C (d : ℚ) * p := by
    ext i
    rw [coeff_map, coeff_C_mul]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hi : i ∈ p.support
    · rw [if_pos hi]
      have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
      have hmul : (d / (p.coeff i).den : ℕ) * (p.coeff i).den = d := Nat.div_mul_cancel hdvd
      have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (p.coeff i).pos.ne'
      have hrat : p.coeff i = ((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ) :=
        (Rat.num_div_den (p.coeff i)).symm
      have hmulQ : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
        exact_mod_cast hmul
      change (((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * p.coeff i
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [hrat, ← hmulQ]
      field_simp
    · rw [if_neg hi, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hP₀_map
    exact mul_ne_zero (C_ne_zero.mpr hd_ne) hp hP₀_map.symm
  have hcont_ne : P₀.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP₀_ne
  refine ⟨P₀.primPart, (d : ℚ) / (P₀.content : ℚ), P₀.isPrimitive_primPart,
    div_ne_zero hd_ne (by exact_mod_cast hcont_ne), ?_⟩
  have hprim_eq : P₀ = C P₀.content * P₀.primPart := P₀.eq_C_content_mul_primPart
  have hmap_eq := congrArg (Polynomial.map (Int.castRingHom ℚ)) hprim_eq
  rw [Polynomial.map_mul, Polynomial.map_C, hP₀_map] at hmap_eq
  have hcQ : ((P₀.content : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hcont_ne
  have hmul : C ((P₀.content : ℤ) : ℚ) * (P₀.primPart.map (Int.castRingHom ℚ)) =
      C ((P₀.content : ℤ) : ℚ) * (C ((d : ℚ) / (P₀.content : ℚ)) * p) := by
    rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hcQ]
    exact hmap_eq.symm
  exact mul_left_cancel₀ (C_ne_zero.mpr hcQ) hmul

lemma exists_int_factors_of_rat_dvd (n : ℕ) {g : ℚ[X]} (_hg : g.Monic) (hdiv : g ∣ polyQ n) :
    ∃ A B : ℤ[X],
      A * B = ∑ k ∈ Finset.range (n + 1),
        C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k ∧
      A.coeff 0 = 1 ∧
      B.coeff 0 = 1 ∧
      A.natDegree = g.natDegree ∧
      B.natDegree = n - g.natDegree ∧
      A.reverse.Monic ∧
      A.reverse.natDegree = g.natDegree ∧
      A.reverse.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse := by
  set F : ℤ[X] := ∑ k ∈ Finset.range (n + 1),
    C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k
  have hF0 : F.coeff 0 = 1 := by
    rw [polyQZ_coeff, if_pos (Nat.zero_le n)]; norm_num [Nat.centralBinom]
  have hF0_ne : F.coeff 0 ≠ 0 := by rw [hF0]; norm_num
  have hFdeg : F.natDegree = n := polyQZ_natDegree n
  have hFrev_monic : F.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff]
    have htd : F.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0_ne)
    rw [Polynomial.trailingCoeff, htd, hF0]
  have hFrev_deg : F.reverse.natDegree = n := by
    have htd : F.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0_ne)
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero, hFdeg]
  have hFrev_map : F.reverse.map (Int.castRingHom ℚ) = (polyQ n).reverse := by
    ext i
    rw [coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hFdeg, polyQ_natDegree,
      polyQZ_coeff]
    have hq := coeff_family true n (revAt n i)
    simp only [↓reduceIte] at hq
    rw [hq]
    split_ifs
    · exact (Int.cast_natCast _).trans (cQ_cast_rat (revAt n i))
    · simp
  obtain ⟨h, hh⟩ := hdiv
  have hp0 : (polyQ n).coeff 0 = 1 := by
    have hq := coeff_family true n 0
    simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_add, div_one] at hq
    rw [hq]; norm_num [Nat.centralBinom]
  have hgh0 : g.coeff 0 * h.coeff 0 = 1 := by
    rw [← Polynomial.mul_coeff_zero, ← hh, hp0]
  have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul (by rw [hgh0]; norm_num)
  have hrev_eq : (polyQ n).reverse = g.reverse * h.reverse := by
    rw [hh, Polynomial.reverse_mul_of_domain]
  have hgrev_ne : g.reverse ≠ 0 := by
    intro hz
    have h0 := congrArg (fun p : ℚ[X] => p.coeff g.natDegree) hz
    rw [Polynomial.coeff_reverse, revAt_le le_rfl, Nat.sub_self, coeff_zero] at h0
    exact hg0 h0
  obtain ⟨P, c, hPprim, hcne, hPmap⟩ := rat_to_int_prim g.reverse hgrev_ne
  have hP_dvd_map : P.map (Int.castRingHom ℚ) ∣ F.reverse.map (Int.castRingHom ℚ) := by
    rw [hPmap, hFrev_map, hrev_eq]
    refine ⟨C c⁻¹ * h.reverse, ?_⟩
    rw [mul_left_comm (C c * g.reverse) (C c⁻¹), ← mul_assoc (C c⁻¹), ← mul_assoc (C c⁻¹),
      ← C_mul, inv_mul_cancel₀ hcne, map_one, one_mul]
  have hP_dvd : P ∣ F.reverse :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P F.reverse hPprim).2 hP_dvd_map
  obtain ⟨Q, hPQ⟩ := hP_dvd
  have hlead_mul : P.leadingCoeff * Q.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hPQ, hFrev_monic.leadingCoeff]
  have hPu : IsUnit P.leadingCoeff := isUnit_of_dvd_one ⟨Q.leadingCoeff, hlead_mul.symm⟩
  have hPlc_sq : P.leadingCoeff * P.leadingCoeff = 1 := by
    rcases Int.isUnit_iff.mp hPu with h1 | h1 <;> rw [h1] <;> norm_num
  let A_rev : ℤ[X] := C P.leadingCoeff * P
  let B_rev : ℤ[X] := C P.leadingCoeff * Q
  have hA_rev_mul_B_rev : A_rev * B_rev = F.reverse := by
    dsimp [A_rev, B_rev]
    rw [mul_mul_mul_comm, ← C_mul, hPlc_sq, map_one, one_mul, ← hPQ]
  have hA_rev_monic : A_rev.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hPlc_sq
  have hB_rev_monic : B_rev.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hlead_mul
  have hrev0 : F.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_reverse, revAt_zero, hFdeg, polyQZ_coeff, if_pos le_rfl]
    exact_mod_cast cQ_ne_zero n
  have hAB0 : A_rev.coeff 0 * B_rev.coeff 0 ≠ 0 := by
    rwa [← Polynomial.mul_coeff_zero, hA_rev_mul_B_rev]
  have hA_rev0 : A_rev.coeff 0 ≠ 0 := left_ne_zero_of_mul hAB0
  have hB_rev0 : B_rev.coeff 0 ≠ 0 := right_ne_zero_of_mul hAB0
  have hg_td : g.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg0)
  have hgrev_deg : g.reverse.natDegree = g.natDegree := by
    rw [Polynomial.reverse_natDegree, hg_td, Nat.sub_zero]
  have hgrev_lc : g.reverse.leadingCoeff = g.coeff 0 := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hg_td]
  have hA_rev_map : A_rev.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse := by
    have h1 : A_rev.map (Int.castRingHom ℚ) = C ((P.leadingCoeff : ℚ) * c) * g.reverse := by
      dsimp [A_rev]
      rw [Polynomial.map_mul, Polynomial.map_C, hPmap, ← mul_assoc, ← C_mul]
      rfl
    have hlc1 : (A_rev.map (Int.castRingHom ℚ)).leadingCoeff = 1 :=
      (hA_rev_monic.map (Int.castRingHom ℚ)).leadingCoeff
    rw [h1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hgrev_lc] at hlc1
    have hc_eq : (P.leadingCoeff : ℚ) * c = (g.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_left hlc1
    rw [h1, hc_eq]
  have hA_rev_deg : A_rev.natDegree = g.natDegree := by
    have h1 := hA_rev_monic.natDegree_map (Int.castRingHom ℚ)
    rw [hA_rev_map, Polynomial.natDegree_C_mul (inv_ne_zero hg0), hgrev_deg] at h1
    exact h1.symm
  have hB_rev_deg : B_rev.natDegree = n - g.natDegree := by
    have hsum : A_rev.natDegree + B_rev.natDegree = n := by
      rw [← hA_rev_monic.natDegree_mul hB_rev_monic, hA_rev_mul_B_rev, hFrev_deg]
    omega
  let A : ℤ[X] := A_rev.reverse
  let B : ℤ[X] := B_rev.reverse
  have hA_rev_td : A_rev.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hA_rev0)
  have hB_rev_td : B_rev.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hB_rev0)
  have hAB : A * B = F := by
    dsimp [A, B]
    rw [← Polynomial.reverse_mul_of_domain, hA_rev_mul_B_rev,
      reverse_reverse_of_coeff_zero_ne_zero hF0_ne]
  have hA_rev_rev : A.reverse = A_rev := reverse_reverse_of_coeff_zero_ne_zero hA_rev0
  have hA0 : A.coeff 0 = 1 := by
    dsimp [A]
    rw [Polynomial.coeff_zero_reverse]
    exact hA_rev_monic.leadingCoeff
  have hB0 : B.coeff 0 = 1 := by
    dsimp [B]
    rw [Polynomial.coeff_zero_reverse]
    exact hB_rev_monic.leadingCoeff
  have hA_deg : A.natDegree = g.natDegree := by
    dsimp [A]
    rw [Polynomial.reverse_natDegree, hA_rev_td, Nat.sub_zero, hA_rev_deg]
  have hB_deg : B.natDegree = n - g.natDegree := by
    dsimp [B]
    rw [Polynomial.reverse_natDegree, hB_rev_td, Nat.sub_zero, hB_rev_deg]
  exact ⟨A, B, hAB, hA0, hB0, hA_deg, hB_deg, hA_rev_rev ▸ hA_rev_monic,
    hA_rev_rev ▸ hA_rev_deg, hA_rev_rev ▸ hA_rev_map⟩


end OMA.A115257Cubic.ParentLemmas

namespace OMA.A115257Cubic.ParentLemmas

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

private lemma tQ_succ (k : ℕ) :
    (((Nat.centralBinom (k + 1)) ^ 2 / (k + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k + 1) =
      (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k) := by
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have h' : (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) / ((k : ℝ) + 1) :=
    (eq_div_iff hk).2 (by linarith only [h])
  rw [cQ_cast_real (k + 1), cQ_cast_real k, h', pow_succ]
  push_cast
  field_simp
  ring

private lemma tQ_le_inv_two_sq {k : ℕ} (hk : 1 ≤ k) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k ≤ 1 / (2 * ((k : ℝ) + 1) ^ 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : (Nat.centralBinom 1) ^ 2 / (1 + 1) = 2 := by decide
    rw [h1]; norm_num
  | succ k hk ih =>
    rw [tQ_succ]
    have hpos : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    calc
      (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
          ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k)
        ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (1 / (2 * ((k : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left ih hpos
      _ ≤ 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk0 : (0 : ℝ) ≤ k := by positivity
          nlinarith [sq_nonneg ((k : ℝ) + 1), pow_nonneg hk0 3]

private lemma tQ_ge_inv_four_mul {k : ℕ} (hk : 1 ≤ k) :
    1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) ≤
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : (Nat.centralBinom 1) ^ 2 / (1 + 1) = 2 := by decide
    rw [h1]; norm_num
  | succ k hk ih =>
    rw [tQ_succ]
    have hpos : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    calc
      1 / (4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))
        ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (1 / (4 * (k : ℝ) * ((k : ℝ) + 1))) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith [sq_nonneg ((k : ℝ) + 1), pow_nonneg (show (0 : ℝ) ≤ k by linarith) 3]
      _ ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih hpos

private lemma tQ_sub_pos (k : ℕ) :
    0 < (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k -
        (((Nat.centralBinom (k + 1)) ^ 2 / (k + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k + 1) := by
  rw [tQ_succ]
  have hlt : (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have htk : 0 < (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k := by
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have := mul_lt_mul_of_pos_right hlt htk
  linarith

private lemma tQ_diff_le_inv_cube {k : ℕ} (hk : 2 ≤ k) :
    (((Nat.centralBinom (k - 1)) ^ 2 / (k - 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k - 1) -
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k ≤ 1 / (k : ℝ) ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : 2 + m - 1 = m + 1 := by omega
  have hadd : 2 + m = (m + 1) + 1 := by omega
  rw [hsub, hadd]
  let tm : ℝ := (((Nat.centralBinom (m + 1)) ^ 2 / (m + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (m + 1)
  have htk : tm ≤ 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := tQ_le_inv_two_sq (by omega)
  have hfact : tm -
      (((Nat.centralBinom (m + 1 + 1)) ^ 2 / (m + 1 + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (m + 1 + 1) =
      (8 * ((m + 1 : ℕ) : ℝ) + 7) /
        (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * tm := by
    dsimp [tm]
    rw [tQ_succ (m + 1)]
    field_simp
    ring
  change tm - _ ≤ _
  rw [hfact]
  have hpos : 0 ≤ (8 * ((m + 1 : ℕ) : ℝ) + 7) /
      (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) := by positivity
  calc
    (8 * ((m + 1 : ℕ) : ℝ) + 7) /
        (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * tm
      ≤ (8 * ((m + 1 : ℕ) : ℝ) + 7) /
          (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) *
          (1 / (2 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left htk hpos
    _ ≤ 1 / (((m + 1 + 1 : ℕ) : ℝ)) ^ 3 := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm0 : (0 : ℝ) ≤ m := by positivity
        nlinarith [sq_nonneg ((m : ℝ) + 2), pow_nonneg hm0 3]

private lemma polyQ_eval_complex (n : ℕ) (z : ℂ) :
    ((polyQ n).map (algebraMap ℚ ℂ)).eval z =
      ∑ k ∈ Finset.range (n + 1),
        (((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k : ℝ) : ℂ) * (16 * z) ^ k := by
  rw [polyQ, Polynomial.map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eq_ratCast]
  have h1 : (((Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) : ℚ) : ℂ) =
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℂ) := by
    rw [← cQ_cast_rat k]
    norm_cast
  rw [h1]
  push_cast
  rw [mul_pow]
  field_simp

lemma polyQ_root_norm_gt (n : ℕ) {z : ℂ}
    (hz : ((polyQ n).map (algebraMap ℚ ℂ)).eval z = 0) :
    1 / 16 < ‖z‖ := by
  let tQ (k : ℕ) : ℝ := (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k
  have ht0 : tQ 0 = 1 := by dsimp [tQ]; norm_num [Nat.centralBinom]
  have ht_pos : ∀ k, 0 < tQ k := fun k => by
    dsimp [tQ]
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have hsum_lt : ∑ k ∈ Finset.Icc 1 n, tQ k < 1 / 2 := by
    have htele : ∀ j : ℕ, ∑ k ∈ Finset.Icc 1 j, (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) =
        1 / 2 - 1 / (2 * ((j : ℝ) + 1)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), ih]
        push_cast; field_simp; ring
    calc
      ∑ k ∈ Finset.Icc 1 n, tQ k
        ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          calc
            tQ k ≤ 1 / (2 * ((k : ℝ) + 1) ^ 2) := tQ_le_inv_two_sq hk1
            _ ≤ 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hk0 : (0 : ℝ) ≤ k := by positivity
                nlinarith
      _ = 1 / 2 - 1 / (2 * ((n : ℝ) + 1)) := htele n
      _ < 1 / 2 := by
        have hpos : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
        linarith
  by_contra! hle
  have hw : ‖16 * z‖ ≤ 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  rw [polyQ_eval_complex, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)] at hz
  change (tQ 0 : ℂ) * (16 * z) ^ 0 + ∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k = 0 at hz
  rw [ht0] at hz
  have hsum_eq : ∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k = -1 := by
    simp only [Complex.ofReal_one, pow_zero, mul_one] at hz
    linear_combination hz
  have hnorm1 : 1 = ‖∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k‖ := by
    rw [hsum_eq, norm_neg, norm_one]
  have hico : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hico] at hnorm1
  have hle_sum : ‖∑ k ∈ Finset.Icc 1 n, (tQ k : ℂ) * (16 * z) ^ k‖ ≤ ∑ k ∈ Finset.Icc 1 n, tQ k := by
    calc
      ‖∑ k ∈ Finset.Icc 1 n, (tQ k : ℂ) * (16 * z) ^ k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖(tQ k : ℂ) * (16 * z) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, tQ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_pos k).le, norm_pow]
        have hpow : ‖16 * z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
        nlinarith [ht_pos k]
  linarith

lemma abel_root_norm_lt {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
    (h1 : 64 * D * n < (n + 1) ^ 2)
    (h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2))
    {z : ℂ} (hz : ((polyQ n).map (algebraMap ℚ ℂ)).eval z = 0) :
    ‖16 * z‖ < 1 + 1 / (D : ℝ) := by
  let tQ (k : ℕ) : ℝ := (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k
  have ht0 : tQ 0 = 1 := by dsimp [tQ]; norm_num [Nat.centralBinom]
  have ht_pos : ∀ k, 0 < tQ k := fun k => by
    dsimp [tQ]
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have habel_id : ∀ j : ℕ, ∀ w : ℂ,
      (1 - w) * (∑ k ∈ Finset.range (j + 1), (tQ k : ℂ) * w ^ k) =
        1 - (∑ k ∈ Finset.Icc 1 j, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)) -
          (tQ j : ℂ) * w ^ (j + 1) := by
    intro j w
    induction j with
    | zero => simp [ht0]
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel, Complex.ofReal_sub]
      ring
  by_contra! hge
  set w : ℂ := 16 * z
  set s : ℝ := ‖w‖
  have hs_ge : 1 + 1 / (D : ℝ) ≤ s := hge
  have hs1 : 1 < s := by
    have : (0 : ℝ) < 1 / (D : ℝ) := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have habel := habel_id n w
  have heval : ∑ k ∈ Finset.range (n + 1), (tQ k : ℂ) * w ^ k = 0 := by
    simpa [tQ, w] using (polyQ_eval_complex n z).symm.trans hz
  rw [heval, mul_zero] at habel
  have htn_eq : (tQ n : ℂ) * w ^ (n + 1) =
      1 - ∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k) :=
    (sub_eq_zero.mp habel.symm).symm
  have htn_le : tQ n * s ^ (n + 1) ≤ 1 + ∑ k ∈ Finset.Icc 1 n, (tQ (k - 1) - tQ k) * s ^ k := by
    have hnorm := congrArg norm htn_eq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le, norm_pow] at hnorm
    rw [hnorm]
    calc
      ‖(1 : ℂ) - ∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.Icc 1 n, ‖(((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖ := by
          rw [norm_one]
          linarith [norm_sum_le (Finset.Icc 1 n) (fun k => (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k))]
      _ = 1 + ∑ k ∈ Finset.Icc 1 n, (tQ (k - 1) - tQ k) * s ^ k := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hpos : 0 ≤ tQ (k - 1) - tQ k := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact (tQ_sub_pos j).le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_pow]
  set m : ℕ := n / 2
  have hmn : m ≤ n := by omega
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext x; simp [Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj] at htn_le
  have hpart1 : ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ k < s ^ m := by
    have htele : ∀ j : ℕ, ∑ k ∈ Finset.Icc 1 j, (tQ (k - 1) - tQ k) = 1 - tQ j := by
      intro j
      induction j with
      | zero => simp [ht0]
      | succ j ih =>
        rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc
      ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ k
        ≤ ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ m := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hpos : 0 ≤ tQ (k - 1) - tQ k := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact (tQ_sub_pos j).le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1.le hkm) hpos
      _ = (1 - tQ m) * s ^ m := by rw [← Finset.sum_mul, htele m]
      _ < 1 * s ^ m := mul_lt_mul_of_pos_right (by linarith [ht_pos m]) (pow_pos hs0 m)
      _ = s ^ m := one_mul _
  have hgeom_all : ∀ j : ℕ, m ≤ j →
      (s - 1) * ∑ k ∈ Finset.Icc (m + 1) j, s ^ k = s ^ (j + 1) - s ^ (m + 1) := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      have : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, mul_zero, sub_self]
    | succ k hmk ih =>
      rw [show Finset.Icc (m + 1) (k + 1) = insert (k + 1) (Finset.Icc (m + 1) k) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), mul_add, ih]
      ring
  have hgeom := hgeom_all n hmn
  have hpart2 : ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k <
      ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) := by
    have hsum_le : ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k ≤
        (1 / ((m : ℝ) + 1) ^ 3) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hkm : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hdiff : tQ (k - 1) - tQ k ≤ 1 / (k : ℝ) ^ 3 := tQ_diff_le_inv_cube hk2
      have hinv : 1 / (k : ℝ) ^ 3 ≤ 1 / ((m : ℝ) + 1) ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        have hmkR : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
        gcongr
      exact mul_le_mul_of_nonneg_right (hdiff.trans hinv) (pow_nonneg hs0.le k)
    have hsum_lt : ∑ k ∈ Finset.Icc (m + 1) n, s ^ k < (D : ℝ) * s ^ (n + 1) := by
      have hsm : 0 < s ^ (m + 1) := pow_pos hs0 (m + 1)
      have hs1_ge : 1 / (D : ℝ) ≤ s - 1 := by linarith
      have hmul : (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k ≤
          (s - 1) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k :=
        mul_le_mul_of_nonneg_right hs1_ge (Finset.sum_nonneg fun _ _ => pow_nonneg hs0.le _)
      rw [hgeom] at hmul
      have hlt' : (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k < s ^ (n + 1) := by linarith
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      rwa [one_div, inv_mul_lt_iff₀ hDpos] at hlt'
    calc
      ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k
        ≤ (1 / ((m : ℝ) + 1) ^ 3) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k := hsum_le
      _ < (1 / ((m : ℝ) + 1) ^ 3) * ((D : ℝ) * s ^ (n + 1)) :=
          mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) := by ring
  have htn_lb : 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) ≤ tQ n := tQ_ge_inv_four_mul (by omega)
  have h1_le_sm : (1 : ℝ) ≤ s ^ m := one_le_pow₀ hs1.le
  have hpow_ge : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ s ^ (n + 1 - m) :=
    h2.trans (pow_le_pow_left₀ (by positivity) hs_ge _)
  have hpart1_total : 1 + s ^ m ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) := by
    have hsplit_pow : s ^ (n + 1) = s ^ m * s ^ (n + 1 - m) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit_pow]
    have h2' : 2 ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1 - m) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hmul : 2 * s ^ m ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * (s ^ m * s ^ (n + 1 - m)) := by
      rw [← mul_assoc, mul_comm (1 / _), mul_assoc]
      nlinarith [pow_pos hs0 m]
    linarith
  have hpart2_coeff : (D : ℝ) / ((m : ℝ) + 1) ^ 3 < 1 / (8 * (n : ℝ) * ((n : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2m : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (show n + 1 ≤ 2 * (m + 1) by omega)
    have hcube : ((n : ℝ) + 1) ^ 3 ≤ 8 * ((m : ℝ) + 1) ^ 3 := by
      have : ((n : ℝ) + 1) ^ 3 ≤ (2 * ((m : ℝ) + 1)) ^ 3 := by gcongr
      linarith
    have h1R : 64 * (D : ℝ) * (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by exact_mod_cast h1
    have h1R' : 64 * (D : ℝ) * (n : ℝ) * ((n : ℝ) + 1) < ((n : ℝ) + 1) ^ 3 := by
      nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    nlinarith
  have hpart2_total : ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) <
      (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) :=
    mul_lt_mul_of_pos_right hpart2_coeff (pow_pos hs0 (n + 1))
  have htn_total : (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) ≤ tQ n * s ^ (n + 1) :=
    mul_le_mul_of_nonneg_right htn_lb (pow_nonneg hs0.le (n + 1))
  have hsum_half : (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) +
      (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) =
      (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  linarith

lemma bernoulli_exp_bound (D q₀ : ℕ) (hD : 0 < D) (hq0 : 3 ≤ q₀)
    (hbase : 16 * (2 * (D : ℝ) * ((q₀ : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ q₀) :
    ∀ n : ℕ, 2 * D * q₀ ≤ n →
      16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2) := by
  have htwo : (2 : ℝ) ≤ (1 + 1 / (D : ℝ)) ^ D := by
    have hge2 : (-2 : ℝ) ≤ 1 / (D : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    have h := one_add_mul_le_pow hge2 D
    have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [mul_one_div_cancel hDne] at h
    linarith
  have hstep : ∀ q : ℕ, q₀ ≤ q → 16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact hbase
    | succ q hq ih =>
      rw [pow_succ' (2 : ℝ) q]
      have hsq : ((q : ℝ) + 1 + 1) ^ 2 ≤ 2 * ((q : ℝ) + 1) ^ 2 := by
        have : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
        nlinarith
      calc
        16 * (2 * (D : ℝ) * (((q + 1 : ℕ) : ℝ) + 1)) ^ 2
          = 16 * (2 * (D : ℝ)) ^ 2 * ((q : ℝ) + 1 + 1) ^ 2 := by push_cast; ring
        _ ≤ 16 * (2 * (D : ℝ)) ^ 2 * (2 * ((q : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 * (16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2) := by ring
        _ ≤ 2 * (2 : ℝ) ^ q := by linarith
  intro n hn
  set K := n + 1 - n / 2
  set q := K / D
  have hK_ge : D * q₀ ≤ K := by
    have h2K : n ≤ 2 * K := by omega
    have : 2 * (D * q₀) ≤ 2 * K := by linarith
    omega
  have hq_ge : q₀ ≤ q := (Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; exact hK_ge)
  have hn_lt : n + 1 ≤ 2 * D * (q + 1) := by
    have hK_lt : K < D * (q + 1) := Nat.lt_mul_div_succ K hD
    have h2K : n + 1 ≤ 2 * K := by omega
    nlinarith
  have h1 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ 16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2 := by
    have hnR : (n : ℝ) + 1 ≤ 2 * (D : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hn_lt
    have hnR' : (n : ℝ) ≤ 2 * (D : ℝ) * ((q : ℝ) + 1) := by linarith
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have h2 : (2 : ℝ) ^ q ≤ (1 + 1 / (D : ℝ)) ^ K := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo q
    rw [← pow_mul] at hpow
    have hDq_le : D * q ≤ K := Nat.mul_div_le K D
    have h1le : (1 : ℝ) ≤ 1 + 1 / (D : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    exact hpow.trans (pow_le_pow_right₀ h1le hDq_le)
  exact h1.trans ((hstep q hq_ge).trans h2)

/-- Product of norms of roots of a monic cubic over `ℂ` via `Complex.exists_root`. -/
private lemma monic_cubic_root_norm_bounds {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    {L U : ℝ} (hL : 0 < L)
    (hbounds : ∀ z : ℂ, (A.map (Int.castRingHom ℂ)).eval z = 0 → L < ‖z‖ ∧ ‖z‖ < U) :
    L ^ 3 < |(A.coeff 0 : ℝ)| ∧ |(A.coeff 0 : ℝ)| < U ^ 3 := by
  set P : ℂ[X] := A.map (Int.castRingHom ℂ)
  have hPm : P.Monic := hAm.map (Int.castRingHom ℂ)
  have hPd : P.natDegree = 3 := (hAm.natDegree_map _).trans hAd
  -- Extract first root r₁
  have hP_deg_pos : 0 < P.degree := by rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; decide
  obtain ⟨r₁, hr₁⟩ := Complex.exists_root hP_deg_pos
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hX1 : (X - C r₁ : ℂ[X]).Monic := Polynomial.monic_X_sub_C r₁
  have hQ₂m : Q₂.Monic := by
    have := congrArg Polynomial.leadingCoeff hQ₂
    rw [Polynomial.leadingCoeff_mul, hX1.leadingCoeff, one_mul, hPm.leadingCoeff] at this
    exact this.symm
  have hQ₂d : Q₂.natDegree = 2 := by
    have := congrArg Polynomial.natDegree hQ₂
    rw [hX1.natDegree_mul hQ₂m, Polynomial.natDegree_X_sub_C, hPd] at this
    omega
  -- Extract second root r₂
  have hQ₂_deg_pos : 0 < Q₂.degree := by rw [Polynomial.degree_eq_natDegree hQ₂m.ne_zero, hQ₂d]; decide
  obtain ⟨r₂, hr₂⟩ := Complex.exists_root hQ₂_deg_pos
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂
  have hX2 : (X - C r₂ : ℂ[X]).Monic := Polynomial.monic_X_sub_C r₂
  have hQ₁m : Q₁.Monic := by
    have := congrArg Polynomial.leadingCoeff hQ₁
    rw [Polynomial.leadingCoeff_mul, hX2.leadingCoeff, one_mul, hQ₂m.leadingCoeff] at this
    exact this.symm
  have hQ₁d : Q₁.natDegree = 1 := by
    have := congrArg Polynomial.natDegree hQ₁
    rw [hX2.natDegree_mul hQ₁m, Polynomial.natDegree_X_sub_C, hQ₂d] at this
    omega
  -- Third root r₃ = -Q₁.coeff 0
  set r₃ : ℂ := -Q₁.coeff 0
  have hQ₁_eq : Q₁ = X - C r₃ := by
    rw [hQ₁m.eq_X_add_C hQ₁d, show r₃ = -Q₁.coeff 0 from rfl, map_neg, sub_neg_eq_add]
  have hP_fact : P = (X - C r₁) * ((X - C r₂) * (X - C r₃)) := by
    rw [hQ₂, hQ₁, hQ₁_eq]
  have hr₁_eval : P.eval r₁ = 0 := Polynomial.IsRoot.def.mp hr₁
  have hr₂_eval : P.eval r₂ = 0 := by rw [hP_fact]; simp
  have hr₃_eval : P.eval r₃ = 0 := by rw [hP_fact]; simp
  have hP0 : P.coeff 0 = -(r₁ * r₂ * r₃) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP_fact]
    simp; ring
  have hnorm_eq : |(A.coeff 0 : ℝ)| = ‖r₁‖ * (‖r₂‖ * ‖r₃‖) := by
    have h1 : ‖P.coeff 0‖ = |(A.coeff 0 : ℝ)| := by
      dsimp [P]
      rw [Polynomial.coeff_map, eq_intCast]
      simp
    rw [← h1, hP0, norm_neg, norm_mul, norm_mul, mul_assoc]
  rw [hnorm_eq]
  have hb1 := hbounds r₁ hr₁_eval
  have hb2 := hbounds r₂ hr₂_eval
  have hb3 := hbounds r₃ hr₃_eval
  have hn1 : 0 < ‖r₁‖ := lt_trans hL hb1.1
  have hn2 : 0 < ‖r₂‖ := lt_trans hL hb2.1
  have hn3 : 0 < ‖r₃‖ := lt_trans hL hb3.1
  constructor
  · calc L ^ 3 = L * (L * L) := by ring
      _ < ‖r₁‖ * (‖r₂‖ * ‖r₃‖) :=
          mul_lt_mul'' hb1.1 (mul_lt_mul'' hb2.1 hb3.1 hL.le hL.le) hL.le (by positivity)
  · calc ‖r₁‖ * (‖r₂‖ * ‖r₃‖)
      < U * (U * U) :=
          mul_lt_mul'' hb1.2 (mul_lt_mul'' hb2.2 hb3.2 hn2.le hn3.le) hn1.le (by positivity)
      _ = U ^ 3 := by ring

lemma cubic_const_bounds {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
    (h1 : 64 * D * n < (n + 1) ^ 2)
    (h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2))
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse) :
    (16 / (1 + 1 / (D : ℝ))) ^ 3 < |(A.coeff 0 : ℝ)| ∧ |(A.coeff 0 : ℝ)| < 4096 := by
  have h16 : (16 : ℝ) ^ 3 = 4096 := by norm_num
  rw [← h16]
  apply monic_cubic_root_norm_bounds hAm hAd (by positivity)
  intro y hy
  have hAmapC : A.map (Int.castRingHom ℂ) =
      (C (g.coeff 0)⁻¹ * g.reverse).map (algebraMap ℚ ℂ) := by
    rw [← hAmap, Polynomial.map_map]
    rfl
  have hg0 : g.coeff 0 ≠ 0 := by
    have hp0 : (polyQ n).coeff 0 = 1 := by
      have hq := coeff_family true n 0
      simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_add, div_one] at hq
      rw [hq]; norm_num [Nat.centralBinom]
    obtain ⟨h, hh⟩ := hdiv
    have : g.coeff 0 * h.coeff 0 = 1 := by rw [← Polynomial.mul_coeff_zero, ← hh, hp0]
    exact left_ne_zero_of_mul (by rw [this]; norm_num)
  have hgrev_eval : (g.reverse.map (algebraMap ℚ ℂ)).eval y = 0 := by
    rw [hAmapC, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hy
    have hinv_ne : (algebraMap ℚ ℂ) (g.coeff 0)⁻¹ ≠ 0 :=
      (_root_.map_ne_zero _).mpr (inv_ne_zero hg0)
    exact (mul_eq_zero.mp hy).resolve_left hinv_ne
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_reverse] at hgrev_eval
    have hglc : g.leadingCoeff ≠ 0 := by
      intro hl
      have hgzero : g = 0 := Polynomial.leadingCoeff_eq_zero.mp hl
      rw [hgzero, Polynomial.reverse_zero, mul_zero] at hAmap
      have := congrArg Polynomial.leadingCoeff hAmap
      rw [(hAm.map _).leadingCoeff, Polynomial.leadingCoeff_zero] at this
      norm_num at this
    exact (_root_.map_ne_zero (algebraMap ℚ ℂ)).mpr hglc hgrev_eval
  have hg_eval_inv : (g.map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
    have hdeg_map : (g.map (algebraMap ℚ ℂ)).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective g
    have hdeg_rev : (g.reverse.map (algebraMap ℚ ℂ)).natDegree ≤ g.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
      exact Polynomial.reverse_natDegree_le g
    have hrel : (g.reverse.map (algebraMap ℚ ℂ)).eval y =
        y ^ g.natDegree * (g.map (algebraMap ℚ ℂ)).eval y⁻¹ := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg_rev (Nat.lt_succ_self _)),
        Polynomial.eval_eq_sum_range, hdeg_map, Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range (g.natDegree + 1),
          y ^ g.natDegree * ((g.map (algebraMap ℚ ℂ)).coeff k * y⁻¹ ^ k) =
          (algebraMap ℚ ℂ (g.coeff k)) * y ^ (g.natDegree - k) := by
        intro k hk
        have hkle : k ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.coeff_map, mul_left_comm, inv_pow, ← div_eq_mul_inv,
          pow_sub₀ y hy_ne hkle]
        ring
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_range_reflect (fun k => algebraMap ℚ ℂ (g.coeff k) * y ^ (g.natDegree - k))
        (g.natDegree + 1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub1 : g.natDegree + 1 - 1 - i = g.natDegree - i := by omega
      have hsub2 : g.natDegree - (g.natDegree - i) = i := by omega
      rw [hsub1, hsub2, Polynomial.coeff_map, Polynomial.coeff_reverse, revAt_le hile]
    rw [hrel] at hgrev_eval
    exact (mul_eq_zero.mp hgrev_eval).resolve_left (pow_ne_zero _ hy_ne)
  have hQ_eval : ((polyQ n).map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
    obtain ⟨h, hh⟩ := hdiv
    rw [hh, Polynomial.map_mul, Polynomial.eval_mul, hg_eval_inv, zero_mul]
  have hgt := polyQ_root_norm_gt n hQ_eval
  have hlt := abel_root_norm_lt hD hn h1 h2 hQ_eval
  rw [norm_inv] at hgt
  rw [norm_mul, Complex.norm_ofNat, norm_inv] at hlt
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    have hlt' : 16 < (1 + 1 / (D : ℝ)) * ‖y‖ := by rwa [mul_inv_lt_iff₀ hyn] at hlt
    linarith
  · rw [one_div, inv_lt_inv₀ (by norm_num) hyn] at hgt
    exact hgt

lemma no_cubic_of_v2_two_large {n : ℕ} (hn : 2 ^ 18 + 3 ≤ n)
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (hv2 : (A.coeff 0).natAbs.factorization 2 = 2) : False := by
  have h1 : 64 * 3070 * n < (n + 1) ^ 2 := by nlinarith
  have h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (3070 : ℝ)) ^ (n + 1 - n / 2) :=
    bernoulli_exp_bound 3070 42 (by decide) (by decide) (by norm_num) n (by omega)
  obtain ⟨hlo, hhi⟩ := cubic_const_bounds (D := 3070) (by decide) (by omega) h1 h2 hdiv hAm hAd hAmap
  have h4092 : (4092 : ℝ) < (16 / (1 + 1 / (3070 : ℝ))) ^ 3 := by norm_num
  have hlo' : (4092 : ℝ) < |(A.coeff 0 : ℝ)| := lt_trans h4092 hlo
  have habs : |(A.coeff 0 : ℝ)| = ((A.coeff 0).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hnat_lo : 4092 < (A.coeff 0).natAbs := by rw [habs] at hlo'; exact_mod_cast hlo'
  have hnat_hi : (A.coeff 0).natAbs < 4096 := by rw [habs] at hhi; exact_mod_cast hhi
  have hne : (A.coeff 0).natAbs ≠ 0 := by omega
  have hd4 : 4 ∣ (A.coeff 0).natAbs := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hne (k := 2)).2 (by omega)
    simpa using this
  omega


end OMA.A115257Cubic.ParentLemmas

namespace OMA.A115257Cubic

open OMA.R_OeisA115257_conjecture_R1

private def pop (k : ℕ) : ℕ := (Nat.digits 2 k).sum

lemma pop_zero : pop 0 = 0 := by decide

lemma pop_bit (n b : ℕ) (hb : b < 2) : pop (2 * n + b) = pop n + b := by
  by_cases h : b ≠ 0 ∨ n ≠ 0
  · rw [show 2 * n + b = b + 2 * n by omega]
    simp [pop, Nat.digits_add 2 (by decide) b n hb h, add_comm]
  · push Not at h
    simp [h.1, h.2]

lemma pop_even (n : ℕ) : pop (2 * n) = pop n := by
  simpa using pop_bit n 0 (by decide)

lemma pop_odd (n : ℕ) : pop (2 * n + 1) = pop n + 1 := pop_bit n 1 (by decide)

lemma pop_succ_val (n : ℕ) : pop (n + 1) + (n + 1).factorization 2 = pop n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let m := n / 2
    rcases (show n = 2*m ∨ n = 2*m+1 by dsimp [m]; omega) with he | ho
    · have hz : (2*m+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [he, hz, pop_even, pop_odd, add_zero]
    · have hm : m < n := by omega
      have hv : (2 * (m + 1)).factorization 2 = (m+1).factorization 2 + 1 := by
        rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.prime_two.factorization_self, add_comm]
      rw [ho, show 2*m+1+1 = 2*(m+1) by omega, pop_even, pop_odd, hv]
      have := ih m hm
      omega

lemma pop_succ_le (n : ℕ) : pop (n+1) ≤ pop n + 1 := by have := pop_succ_val n; omega

lemma pop_bound {u v : ℕ} (h : u ≤ v) : pop v + u ≤ pop u + v := by
  induction v, h using Nat.le_induction with
  | base => rfl
  | succ v hv ih => have := pop_succ_le v; omega

lemma pop_shift (r u s : ℕ) (hs : s < 2^r) : pop (2^r*u+s) = pop u + pop s := by
  induction r generalizing s with
  | zero =>
    have : s = 0 := by simpa using hs
    simp [this, pop_zero]
  | succ r ih =>
    have hdiv : s/2 < 2^r := by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hs
    rw [show 2^(r+1)*u+s = 2*(2^r*u+s/2)+s%2 by
      rw [pow_succ, show (2^r*2)*u=2*(2^r*u) by ring]
      omega,
      pop_bit _ _ (by omega), ih _ hdiv]
    have he := pop_bit (s/2) (s%2) (by omega)
    rw [show 2*(s/2)+s%2=s by omega] at he
    omega

/-- The normalized valuation written with two consecutive binary digit sums. -/
private def val (k : ℕ) : ℤ := (pop k : ℤ) + (pop (k+1) : ℤ) - 1

lemma val_eq_factorization (k : ℕ) :
    val k = (((Nat.centralBinom k)^2 / (k+1)).factorization 2 : ℤ) := by
  have ha := A115257Power.aN_val true k
  simp only [if_true] at ha
  rw [A115257Valuation.central_val] at ha
  change ((Nat.centralBinom k ^ 2 / (k + 1)).factorization 2) =
    2 * pop k - (k+1).factorization 2 at ha
  have hpos : 1 ≤ pop (k+1) := A115257Valuation.digit_sum_pos (by omega)
  have hsucc := pop_succ_val k
  have hle : (k+1).factorization 2 ≤ 2*pop k := by omega
  rw [ha, Nat.cast_sub hle]
  push_cast
  unfold val
  omega

lemma val_eight_small (u s : ℕ) (hs : s < 7) :
    val (8*u+s) = 2*(pop u : ℤ) + val s := by
  unfold val
  rw [show 8*u+s+1 = 8*u+(s+1) by omega,
    show (8 : ℕ) = 2^3 by decide, pop_shift 3 u s (by omega),
    pop_shift 3 u (s+1) (by omega)]
  push_cast
  ring

lemma val_eight_seven (u : ℕ) : val (8*u+7) = (pop u : ℤ) + pop (u+1) + 2 := by
  unfold val
  rw [show 8*u+7+1 = 8*(u+1)+0 by omega, show (8:ℕ)=2^3 by decide,
    pop_shift 3 u 7 (by decide), pop_shift 3 (u+1) 0 (by decide), pop_zero, add_zero]
  have h7 : pop 7 = 3 := by decide
  rw [h7]
  push_cast
  ring

lemma val_eight (u : ℕ) : val (8*u) = 2 * (pop u : ℤ) := by
  have h0 : val 0 = 0 := by decide
  simpa [h0] using val_eight_small u 0 (by decide)

lemma val_eight_prefix (u k : ℕ) (hk : k ≤ 8*u) :
    4 * (val (8*u) - val k) ≤ ((8*u : ℕ) : ℤ) - (k : ℤ) := by
  let v := k / 8
  let s := k % 8
  have he : k = 8*v+s := by dsimp [v,s]; omega
  have hs : s < 8 := by dsimp [s]; omega
  have hv : v ≤ u := by omega
  by_cases hs7 : s = 7
  · have hv' : v+1 ≤ u := by omega
    have hb : (pop u : ℤ) + (v+1 : ℕ) ≤ (pop (v+1) : ℤ) + u := by
      exact_mod_cast pop_bound hv'
    have hc := pop_succ_le v
    rw [he, hs7, val_eight, val_eight_seven]
    push_cast
    omega
  · have hs' : s < 7 := by omega
    have hval : (s : ℤ) ≤ 4*val s := by interval_cases s <;> decide
    have hb : (pop u : ℤ) + v ≤ (pop v : ℤ) + u := by exact_mod_cast pop_bound hv
    rw [he, val_eight, val_eight_small v s hs']
    push_cast
    omega

end OMA.A115257Cubic

namespace OMA.A115257Cubic

private def weight (p q k : ℕ) : ℤ := (q : ℤ) * val k - (p : ℤ) * k

private def Endpoints (f : ℕ → ℤ) (n l r : ℕ) : Prop :=
  l ≤ r ∧ r ≤ n ∧ f l = f r ∧
    ∀ k ≤ n, f l ≤ f k ∧ ((k < l ∨ r < k) → f l < f k)

private lemma prefix_weights (u k : ℕ) (hk : k < 8*u) :
    weight 1 3 (8*u) < weight 1 3 k ∧
    weight 2 3 (8*u) < weight 2 3 k ∧
    weight 1 2 (8*u) < weight 1 2 k ∧
    weight 1 1 (8*u) < weight 1 1 k ∧
    weight 3 7 (8*u) < weight 3 7 k := by
  have h := val_eight_prefix u k hk.le
  simp only [weight, Nat.cast_ofNat] at *
  push_cast at h ⊢
  omega

private def tailVal (u s : ℕ) : ℤ := val (8*u+s) - val (8*u)

private lemma tail_small (u s : ℕ) (hs : s < 7) : tailVal u s = val s := by
  unfold tailVal
  rw [val_eight_small u s hs, val_eight]
  omega

private lemma tail_seven (u : ℕ) : tailVal u 7 = (pop (u+1) : ℤ) - pop u + 2 := by
  unfold tailVal
  rw [val_eight_seven, val_eight]
  omega

private lemma tail_seven_even (u : ℕ) (he : u % 2 = 0) : tailVal u 7 = 3 := by
  have hu : u = 2 * (u/2) := by omega
  rw [tail_seven]
  conv_lhs => rw [hu, pop_odd, pop_even]
  push_cast
  omega

private lemma tail_seven_odd (u : ℕ) (ho : u % 2 = 1) : tailVal u 7 ≤ 2 := by
  have hv : 1 ≤ (u+1).factorization 2 := by
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+1 ≠ 0) (k := 1)).1
      (by simpa using (show 2 ∣ u+1 by omega))
  have hp := pop_succ_val u
  rw [tail_seven]
  omega

private def tailWeight (u p q s : ℕ) : ℤ := (q : ℤ)*tailVal u s - (p : ℤ)*s

private lemma shift_weight (u p q s : ℕ) :
    weight p q (8*u+s) = weight p q (8*u) + tailWeight u p q s := by
  unfold weight tailWeight tailVal
  push_cast
  ring

private lemma lift_endpoints {u s p q l r : ℕ}
    (hp : ∀ k < 8*u, weight p q (8*u) < weight p q k)
    (ht : Endpoints (tailWeight u p q) s l r) :
    Endpoints (weight p q) (8*u+s) (8*u+l) (8*u+r) := by
  obtain ⟨hlr, hrs, he, hb⟩ := ht
  refine ⟨by omega, by omega, by rw [shift_weight, shift_weight, he], ?_⟩
  intro k hk
  rw [shift_weight]
  by_cases h : k < 8*u
  · have hz : tailWeight u p q 0 = 0 := by simp [tailWeight, tailVal]
    have hlo := (hb 0 (Nat.zero_le _)).1
    rw [hz] at hlo
    have hlt := hp k h
    exact ⟨by omega, fun _ => by omega⟩
  · let t := k - 8*u
    have heq : k = 8*u+t := by dsimp [t]; omega
    have hts : t ≤ s := by omega
    obtain ⟨hle, hlt⟩ := hb t hts
    rw [heq, shift_weight]
    refine ⟨by omega, fun hs => ?_⟩
    rcases hs with hs | hs
    · have := hlt (Or.inl (by omega))
      omega
    · have := hlt (Or.inr (by omega))
      omega

private lemma val0 : val 0 = 0 := by decide
private lemma val1 : val 1 = 1 := by decide
private lemma val2 : val 2 = 2 := by decide
private lemma val3 : val 3 = 2 := by decide
private lemma val4 : val 4 = 2 := by decide
private lemma val5 : val 5 = 3 := by decide
private lemma val6 : val 6 = 4 := by decide

lemma one_third_endpoints_small (u s : ℕ) (hs : s < 7) :
    Endpoints (weight 1 3) (8*u+s) (8*u) (8*u) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := s) (p := 1) (q := 3) (l := 0) (r := 0)
    (fun k hk => (prefix_weights u k hk).1) (by
      refine ⟨le_rfl, Nat.zero_le _, rfl, ?_⟩
      intro k hk
      have hk' : k < 7 := hk.trans_lt hs
      interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5, val6])

lemma one_third_endpoints_seven_even (u : ℕ) (he : u % 2 = 0) :
    Endpoints (weight 1 3) (8*u+7) (8*u) (8*u) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 7) (p := 1) (q := 3) (l := 0) (r := 0)
    (fun k hk => (prefix_weights u k hk).1) (by
      refine ⟨le_rfl, by decide, rfl, ?_⟩
      intro k hk
      interval_cases k <;>
        norm_num [tailWeight, tail_small, tail_seven_even u he, val0, val1, val2, val3, val4, val5, val6])

lemma one_third_endpoints_seven_odd (u : ℕ) (ho : u % 2 = 1) :
    Endpoints (weight 1 3) (8*u+7) (8*u+7) (8*u+7) := by
  apply lift_endpoints (fun k hk => (prefix_weights u k hk).1)
  refine ⟨le_rfl, le_rfl, rfl, ?_⟩
  intro k hk
  have h7 : tailWeight u 1 3 7 < 0 := by
    unfold tailWeight
    have := tail_seven_odd u ho
    norm_num at *
    omega
  interval_cases k <;>
    norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5, val6] at h7 ⊢ <;> omega

lemma two_thirds_endpoints_three (u : ℕ) :
    Endpoints (weight 2 3) (8*u+3) (8*u) (8*u+3) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 3) (p := 2) (q := 3) (l := 0) (r := 3)
    (fun k hk => (prefix_weights u k hk).2.1) (by
      refine ⟨by decide, le_rfl, by norm_num [tailWeight, tail_small, val0, val3], ?_⟩
      intro k hk
      interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3])

lemma one_half_endpoints_five (u : ℕ) :
    Endpoints (weight 1 2) (8*u+5) (8*u) (8*u+4) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 5) (p := 1) (q := 2) (l := 0) (r := 4)
    (fun k hk => (prefix_weights u k hk).2.2.1) (by
      refine ⟨by decide, by decide, by norm_num [tailWeight, tail_small, val0, val4], ?_⟩
      intro k hk
      interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5])

lemma one_endpoints_five (u : ℕ) :
    Endpoints (weight 1 1) (8*u+5) (8*u+4) (8*u+5) := by
  apply lift_endpoints (fun k hk => (prefix_weights u k hk).2.2.2.1)
  refine ⟨by decide, le_rfl, by norm_num [tailWeight, tail_small, val4, val5], ?_⟩
  intro k hk
  interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5]

lemma three_sevenths_endpoints_seven_even (u : ℕ) (he : u % 2 = 0) :
    Endpoints (weight 3 7) (8*u+7) (8*u) (8*u+7) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 7) (p := 3) (q := 7) (l := 0) (r := 7)
    (fun k hk => (prefix_weights u k hk).2.2.2.2) (by
      refine ⟨by decide, le_rfl, by norm_num [tailWeight, tail_small, tail_seven_even u he, val0], ?_⟩
      intro k hk
      interval_cases k <;>
        norm_num [tailWeight, tail_small, tail_seven_even u he, val0, val1, val2, val3, val4, val5, val6])

end OMA.A115257Cubic

/- A uniform 2-adic restriction on cubic factors of the second A115257 polynomial. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257
open OMA.A115257Cubic.ParentLemmas

private noncomputable def intPolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k

private def coeffVal (U : ℤ[X]) (k : ℕ) : ℤ := (U.coeff k).natAbs.factorization 2

private def coeffWeight (p q : ℕ) (U : ℤ[X]) (k : ℕ) : ℤ :=
  (q : ℤ) * coeffVal U k - (p : ℤ) * k

private lemma coefficient_nonzero_iff {n k : ℕ} : (intPolynomial n).coeff k ≠ 0 ↔ k ≤ n := by
  rw [intPolynomial, polyQZ_coeff]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by exact_mod_cast (cQ_pos k).ne'⟩
  · simp [h]

private lemma int_weight {n k p q : ℕ} (hk : k ≤ n) :
    coeffWeight p q (intPolynomial n) k = weight p q k := by
  rw [coeffWeight, coeffVal, intPolynomial, polyQZ_coeff, if_pos hk,
    Int.natAbs_natCast, weight, val_eq_factorization]

private structure MinimumData (U V : ℤ[X]) (p q L R : ℕ) where
  left : ℕ
  right : ℕ
  minimum : ℤ
  left_le_right : left ≤ right
  right_le_degree : right ≤ U.natDegree
  right_ge_of_sum : R ≤ right + V.natDegree
  left_le_product : left ≤ L
  width_le : right - left ≤ R - L
  left_value : U.coeff left ≠ 0 ∧ coeffWeight p q U left = minimum
  right_value : U.coeff right ≠ 0 ∧ coeffWeight p q U right = minimum
  lower : ∀ i, U.coeff i ≠ 0 → minimum ≤ coeffWeight p q U i
  strict_left : ∀ i < left, U.coeff i ≠ 0 → minimum < coeffWeight p q U i
  strict_right : ∀ i, right < i → U.coeff i ≠ 0 → minimum < coeffWeight p q U i

private lemma factor_endpoints {U V : ℤ[X]} {n p q L R : ℕ}
    (hUV : U*V = intPolynomial n) (hU : U ≠ 0) (hV : V ≠ 0)
    (hq : 0 < q) (hcop : Nat.Coprime p q) (he : Endpoints (weight p q) n L R) :
    Nonempty (MinimumData U V p q L R) := by
  obtain ⟨hLR, hRn, hLRval, h⟩ := he
  have hLn : L ≤ n := hLR.trans hRn
  have hnz (i : ℕ) : (U*V).coeff i ≠ 0 ↔ i ≤ n := hUV ▸ coefficient_nonzero_iff
  have hw (i : ℕ) (hi : i ≤ n) : coeffWeight p q (U*V) i = weight p q i :=
    hUV ▸ int_weight hi
  have hge (i : ℕ) (hi : (U*V).coeff i ≠ 0) : weight p q L ≤ coeffWeight p q (U*V) i := by
    rw [hw i ((hnz i).mp hi)]
    exact (h i ((hnz i).mp hi)).1
  have hl_eq : coeffWeight p q (U*V) L = weight p q L := hw L hLn
  have hr_eq : coeffWeight p q (U*V) R = weight p q L := (hw R hRn).trans hLRval.symm
  have hl_min (i : ℕ) (hi : i < L) (hn : (U*V).coeff i ≠ 0) :
      weight p q L < coeffWeight p q (U*V) i := by
    rw [hw i ((hnz i).mp hn)]
    exact (h i ((hnz i).mp hn)).2 (Or.inl hi)
  have hr_max (i : ℕ) (hi : R < i) (hn : (U*V).coeff i ≠ 0) :
      weight p q L < coeffWeight p q (U*V) i := by
    rw [hw i ((hnz i).mp hn)]
    exact (h i ((hnz i).mp hn)).2 (Or.inr hi)
  obtain ⟨mU, _, LU, RU, LB, RB, _, hlsum, hrsum, hlu, hru, hlb, hrb, _, _, hlow, _,
    hleft, hright, _, _, hstrictl, hstrictr⟩ := dumas_factor_bounds hq hcop hU hV
    hge ((hnz L).mpr hLn) hl_eq hl_min ((hnz R).mpr hRn) hr_eq hr_max
  exact ⟨⟨LU, RU, mU, hlu, hru, by omega, by omega, by omega, hleft, hright, hlow, hstrictl, hstrictr⟩⟩

private lemma zero_endpoints (n : ℕ) : Endpoints (weight 1 (n+1)) n 0 0 := by
  have h0 : val 0 = 0 := by decide
  refine ⟨le_rfl, Nat.zero_le _, rfl, ?_⟩
  intro k hk
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hval : 1 ≤ val k := by
      have hp : 1 ≤ pop k := OMA.R_OeisA115257_conjecture_R1.A115257Valuation.digit_sum_pos (by omega)
      have hps : 1 ≤ pop (k+1) :=
        OMA.R_OeisA115257_conjecture_R1.A115257Valuation.digit_sum_pos (by omega)
      unfold val
      omega
    have hl : (n : ℤ)+1 ≤ ((n : ℤ)+1) * val k := by
      simpa using mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ (n : ℤ)+1)
    simp only [weight, h0, mul_zero, Nat.cast_zero, sub_self, Nat.cast_one, one_mul, Nat.cast_add]
    exact ⟨by omega, fun _ => by omega⟩

private lemma factor_even {U V : ℤ[X]} {n : ℕ} (hUV : U*V = intPolynomial n)
    (hU : U ≠ 0) (hV : V ≠ 0) (hU0 : U.coeff 0 = 1) :
    ∀ k, 0 < k → U.coeff k ≠ 0 → 1 ≤ coeffVal U k := by
  obtain ⟨d⟩ := factor_endpoints hUV hU hV (by omega : 0 < n+1)
    (Nat.coprime_one_left _) (zero_endpoints n)
  have hleft : d.left = 0 := by have := d.left_le_product; omega
  have hval0 : d.minimum = 0 := by
    have h := d.left_value.2
    simpa [hleft, coeffWeight, coeffVal, hU0] using h.symm
  intro k hk hnz
  have hh := d.lower k hnz
  have hnn : 0 ≤ coeffVal U k := by unfold coeffVal; positivity
  unfold coeffWeight at hh
  by_contra! h
  have hz : coeffVal U k = 0 := by omega
  rw [hval0, hz] at hh
  simp at hh
  omega

private lemma rightmost_third_minimum {U V : ℤ[X]} {L : ℕ}
    (d : MinimumData U V 1 3 L L) (hU0 : U.coeff 0 = 1)
    (hU3 : U.coeff 3 ≠ 0) (hdeg : U.natDegree = 3)
    (heven : ∀ i, 0 < i → U.coeff i ≠ 0 → 1 ≤ coeffVal U i) :
    d.right = 0 ∧ 2 ≤ coeffVal U 3 := by
  have h0 : coeffWeight 1 3 U 0 = 0 := by simp [coeffWeight, coeffVal, hU0]
  have h0nz : U.coeff 0 ≠ 0 := by simp [hU0]
  have hall (i : ℕ) (hi : i ≤ 3) (hnz : U.coeff i ≠ 0) : 0 ≤ coeffWeight 1 3 U i := by
    by_cases h : i = 0
    · simp [h, h0]
    · have := heven i (by omega) hnz
      simp only [coeffWeight, Nat.cast_ofNat, Nat.cast_one, one_mul]
      omega
  have hm : 0 ≤ d.minimum := by
    rw [← d.right_value.2]
    exact hall _ (by simpa only [hdeg] using d.right_le_degree) d.right_value.1
  have hl : d.left = 0 := by
    by_contra! h
    have hh := d.strict_left 0 (by omega) h0nz
    rw [h0] at hh
    omega
  have hr : d.right = 0 := by
    have hh := d.width_le
    omega
  have hv := d.strict_right 3 (by omega) hU3
  simp only [coeffWeight, Nat.cast_ofNat, Nat.cast_one, one_mul] at hv
  exact ⟨hr, by omega⟩

/-- In odd degree at least eleven, a cubic factor can occur only in two residue
classes modulo eight. Its monic integral reciprocal has constant-term valuation two. -/
theorem cubic_factor_restrictions_strong {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    (n % 8 = 3 ∨ n % 8 = 5) ∧
    ∃ A : ℤ[X], A.Monic ∧ A.natDegree = 3 ∧
      A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse ∧
      (A.coeff 0).natAbs.factorization 2 = 2 ∧
      (n % 8 = 3 → (4:ℤ) ∣ A.coeff 1) ∧
      (n % 8 = 5 → A.coeff 1 % 4 = 2) := by
  obtain ⟨U,V,hUV,hU0,hV0,hUd,hVd,hrM,hrd,hrMap⟩ := exists_int_factors_of_rat_dvd n hg hdiv
  change U*V = intPolynomial n at hUV
  have hU : U ≠ 0 := fun h => by simp [h] at hU0
  have hV : V ≠ 0 := fun h => by simp [h] at hV0
  rw [hd3] at hUd hVd hrd
  have hU3 : U.coeff 3 ≠ 0 := by
    rw [← hUd, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hU
  have evenCoeffs := factor_even hUV hU hV hU0
  let u := n/8
  let s := n%8
  have hn8 : n = 8*u+s := by dsimp [u,s]; omega
  have hs : s < 8 := by dsimp [s]; omega
  have hsodd : s % 2 = 1 := by obtain ⟨i,hi⟩ := ho; omega
  let r := if s = 7 ∧ u % 2 = 1 then n else 8*u
  have he3 : Endpoints (weight 1 3) n r r := by
    by_cases h7 : s = 7
    · by_cases heu : u % 2 = 0
      · have heq : r = 8*u := by simp [r, heu]
        rw [heq, hn8, h7]
        exact one_third_endpoints_seven_even u heu
      · have hou : u % 2 = 1 := by omega
        have heq : r = n := by simp [r,h7,hou]
        rw [heq, hn8, h7]
        exact one_third_endpoints_seven_odd u hou
    · have heq : r = 8*u := by simp [r,h7]
      rw [heq, hn8]
      exact one_third_endpoints_small u s (by omega)
  obtain ⟨d⟩ := factor_endpoints hUV hU hV (by decide : 0 < 3) (by decide : Nat.Coprime 1 3) he3
  obtain ⟨hdr, hv3lo⟩ := rightmost_third_minimum d hU0 hU3 hUd evenCoeffs
  have hrle : r ≤ n-3 := by simpa [hdr,hVd] using d.right_ge_of_sum
  have hs1 : s ≠ 1 := by
    intro h
    have heq : r = 8*u := by simp [r,h]
    omega
  have hs7 : s ≠ 7 := by
    intro h
    have heu : u % 2 = 0 := by
      by_contra! hbad
      have hou : u % 2 = 1 := by omega
      have hrn : r = n := by simp [r,h,hou]
      omega
    have he : Endpoints (weight 3 7) n (8*u) n := by
      rw [hn8,h]
      exact three_sevenths_endpoints_seven_even u heu
    obtain ⟨j⟩ := factor_endpoints hUV hU hV (by decide : 0 < 7) (by decide : Nat.Coprime 3 7) he
    have hj : j.right = 3 := by have := j.right_ge_of_sum; have := j.right_le_degree; omega
    have hw := j.right_value.2
    have hlo := j.lower 0 (show U.coeff 0 ≠ 0 by simp [hU0])
    simp [hj, coeffWeight, coeffVal, hU0] at hw hlo
    change 2 ≤ ((U.coeff 3).natAbs.factorization 2 : ℤ) at hv3lo
    omega
  have hs35 : s = 3 ∨ s = 5 := by omega
  have hmiddle :
      coeffVal U 3 = 2 ∧ (s = 3 → (4:ℤ) ∣ U.coeff 2) ∧
      (s = 5 → U.coeff 2 % 4 = 2) := by
    rcases hs35 with hs3 | hs5
    · have he : Endpoints (weight 2 3) n (8*u) n := by
        rw [hn8,hs3]
        exact two_thirds_endpoints_three u
      obtain ⟨j⟩ := factor_endpoints hUV hU hV (by decide : 0 < 3) (by decide : Nat.Coprime 2 3) he
      have hj : j.right = 3 := by have := j.right_ge_of_sum; have := j.right_le_degree; omega
      have hw := j.right_value.2
      have hlo := j.lower 0 (show U.coeff 0 ≠ 0 by simp [hU0])
      simp [hj, coeffWeight, coeffVal, hU0] at hw hlo
      change 2 ≤ ((U.coeff 3).natAbs.factorization 2 : ℤ) at hv3lo
      have hv3 : coeffVal U 3 = 2 := by unfold coeffVal; omega
      refine ⟨hv3,fun _ => ?_,fun hn => by omega⟩
      by_cases hz : U.coeff 2 = 0
      · rw [hz]; exact dvd_zero _
      have hv := j.lower 2 hz
      norm_num [coeffWeight, hj, hv3] at hw hv
      have hval : 2 ≤ coeffVal U 2 := by omega
      have hnat : 2 ≤ (U.coeff 2).natAbs.factorization 2 := by
        unfold coeffVal at hval
        exact_mod_cast hval
      have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2)
        (Int.natAbs_ne_zero.mpr hz)).mpr hnat
      exact Int.natAbs_dvd_natAbs.mp (by simpa using h4)
    · have he : Endpoints (weight 1 2) n (8*u) (8*u+4) := by
        rw [hn8,hs5]
        exact one_half_endpoints_five u
      obtain ⟨j⟩ := factor_endpoints hUV hU hV (by decide : 0 < 2) (by decide : Nat.Coprime 1 2) he
      have h0nz : U.coeff 0 ≠ 0 := by simp [hU0]
      have hj2 : 2 ≤ j.right := by have := j.right_ge_of_sum; omega
      have hm0 : j.minimum ≤ 0 := by
        simpa [coeffWeight,coeffVal,hU0] using j.lower 0 h0nz
      have hj : j.right = 2 := by
        have hjle := j.right_le_degree
        by_contra! he
        have h3 : j.right = 3 := by omega
        have hw := j.right_value.2
        rw [h3] at hw
        norm_num [coeffWeight] at hw
        omega
      have h2nz : U.coeff 2 ≠ 0 := hj ▸ j.right_value.1
      have hv2 : coeffVal U 2 = 1 := by
        have hw := j.right_value.2
        rw [hj] at hw
        norm_num [coeffWeight] at hw
        have h2 := evenCoeffs 2 (by decide) h2nz
        omega
      have he' : Endpoints (weight 1 1) n (8*u+4) n := by
        rw [hn8,hs5]
        exact one_endpoints_five u
      obtain ⟨j'⟩ := factor_endpoints hUV hU hV (by decide : 0 < 1) (by decide : Nat.Coprime 1 1) he'
      have hj' : j'.right = 3 := by have := j'.right_ge_of_sum; have := j'.right_le_degree; omega
      have hw := j'.right_value.2
      have hlo := j'.lower 2 h2nz
      rw [hj'] at hw
      norm_num [coeffWeight, hv2] at hw hlo
      have hv3 : coeffVal U 3 = 2 := by
        change 2 ≤ coeffVal U 3 at hv3lo
        omega
      refine ⟨hv3,fun h => by omega,fun _ => ?_⟩
      have hnat : (U.coeff 2).natAbs.factorization 2 = 1 := by
        unfold coeffVal at hv2
        exact_mod_cast hv2
      have hnz := Int.natAbs_ne_zero.mpr h2nz
      have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hnz).mpr (by omega)
      have hi2 : (2:ℤ) ∣ U.coeff 2 := Int.natAbs_dvd_natAbs.mp (by simpa using h2)
      have hi4 : ¬ (4:ℤ) ∣ U.coeff 2 := by
        intro hi4
        have hh : 2^2 ∣ (U.coeff 2).natAbs := by
          simpa using Int.natAbs_dvd_natAbs.mpr hi4
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hnz).mp hh
        omega
      omega
  have he : U.reverse.coeff 0 = U.coeff 3 := by
    rw [coeff_reverse, revAt_le (Nat.zero_le _), Nat.sub_zero, hUd]
  have he1 : U.reverse.coeff 1 = U.coeff 2 := by
    rw [coeff_reverse,revAt_le (by omega),hUd]
  refine ⟨hs35, U.reverse, hrM, hrd, hrMap, ?_, ?_, ?_⟩
  · rw [he]
    have hval := hmiddle.1
    unfold coeffVal at hval
    exact_mod_cast hval
  · rw [he1]
    exact hmiddle.2.1
  · rw [he1]
    exact hmiddle.2.2

theorem cubic_factor_restrictions {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    (n % 8 = 3 ∨ n % 8 = 5) ∧
    ∃ A : ℤ[X], A.Monic ∧ A.natDegree = 3 ∧
      A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse ∧
      (A.coeff 0).natAbs.factorization 2 = 2 := by
  obtain ⟨hn',A,hm,hd,hm',hc,_,_⟩ := cubic_factor_restrictions_strong hn ho hg hd3 hdiv
  exact ⟨hn',A,hm,hd,hm',hc⟩

/-- The nonleading coefficients of a monic integral reciprocal are even
under the integral normalization of a rational cubic divisor. -/
theorem reciprocal_coeffs_even_of_cubic {n : ℕ} {g : ℚ[X]} (hg : g.Monic)
    (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse) :
    (2 : ℤ) ∣ A.coeff 1 ∧ (2 : ℤ) ∣ A.coeff 2 := by
  obtain ⟨U,V,hUV,hU0,hV0,hUd,_,_,_,hUmap⟩ := exists_int_factors_of_rat_dvd n hg hdiv
  change U*V = intPolynomial n at hUV
  have hU : U ≠ 0 := fun h => by simp [h] at hU0
  have hV : V ≠ 0 := fun h => by simp [h] at hV0
  have hUeven (k : ℕ) (hk : 0 < k) : (2 : ℤ) ∣ U.coeff k := by
    by_cases hz : U.coeff k = 0
    · rw [hz]; exact dvd_zero _
    · have hval := factor_even hUV hU hV hU0 k hk hz
      unfold coeffVal at hval
      have hnz : (U.coeff k).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
      have hdvd : 2 ^ 1 ∣ (U.coeff k).natAbs :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hnz).2 (by exact_mod_cast hval)
      apply Int.natAbs_dvd_natAbs.mp
      change 2 ∣ (U.coeff k).natAbs
      simpa only [pow_one] using hdvd
  have he : A = U.reverse := by
    ext k
    have hc := congrArg (fun p : ℚ[X] => p.coeff k) (hAmap.trans hUmap.symm)
    simp only [coeff_map, Int.coe_castRingHom] at hc
    exact_mod_cast hc
  rw [he]
  constructor
  · rw [coeff_reverse, revAt_le (by omega), hUd, hd]
    exact hUeven 2 (by decide)
  · rw [coeff_reverse, revAt_le (by omega), hUd, hd]
    exact hUeven 1 (by decide)

end OMA.A115257Cubic

namespace OMA.A115257Cubic

open Polynomial OeisA115257
open OMA.A115257Cubic.ParentLemmas

theorem no_cubic_factor_of_large_odd {n : ℕ} (hn : 2 ^ 18 + 3 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  have hn' : 11 ≤ n := (by norm_num : 11 ≤ 2 ^ 18 + 3).trans hn
  obtain ⟨_, A, hAm, hAd, hAmap, hv⟩ := cubic_factor_restrictions hn' ho hg hd3 hdiv
  exact no_cubic_of_v2_two_large hn hdiv hAm hAd hAmap hv

theorem bounded_cubic_cases {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    n < 2 ^ 18 + 3 ∧ (n % 8 = 3 ∨ n % 8 = 5) := by
  exact ⟨lt_of_not_ge (fun h => no_cubic_factor_of_large_odd h ho hg hd3 hdiv),
    (cubic_factor_restrictions hn ho hg hd3 hdiv).1⟩

end OMA.A115257Cubic

/- Nonnegative forward differences of scaled A115257 coefficients. -/

namespace OMA.A115257Cubic

private def difference (f : ℕ → ℝ) (m : ℕ) : ℝ := f m - f (m+1)

private def differences : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | j+1, f => difference (differences j f)

private def CompleteMonotone (f : ℕ → ℝ) : Prop := ∀ j m, 0 ≤ differences j f m

lemma difference_shift (f : ℕ → ℝ) (j m : ℕ) :
    differences j (fun k => f (k+1)) m = differences j f (m+1) := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    simp only [differences, difference]
    rw [ih m, ih (m+1)]

lemma differences_difference (f : ℕ → ℝ) (j m : ℕ) :
    differences j (difference f) m = differences (j+1) f m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    simp only [differences, difference]
    rw [ih m, ih (m+1)]
    rfl

lemma differences_add (f g : ℕ → ℝ) (j m : ℕ) :
    differences j (fun k => f k+g k) m = differences j f m+differences j g m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    simp only [differences, difference]
    rw [ih m, ih (m+1)]
    ring

lemma completeMonotone_mul {f g : ℕ → ℝ} (hf : CompleteMonotone f)
    (hg : CompleteMonotone g) : CompleteMonotone (fun k => f k*g k) := by
  intro j
  induction j generalizing f g with
  | zero => intro m; exact mul_nonneg (hf 0 m) (hg 0 m)
  | succ j ih =>
    intro m
    have hshift : CompleteMonotone (fun k => f (k+1)) := by
      intro j' m'
      rw [difference_shift]
      exact hf _ _
    have hfd : CompleteMonotone (difference f) := by
      intro j' m'
      rw [differences_difference]
      exact hf _ _
    have hgd : CompleteMonotone (difference g) := by
      intro j' m'
      rw [differences_difference]
      exact hg _ _
    have he : difference (fun k => f k*g k) =
        (fun k => difference f k*g k + f (k+1)*difference g k) := by
      funext k
      unfold difference
      ring
    rw [← differences_difference, he, differences_add]
    exact add_nonneg (ih hfd hg m) (ih hshift hgd m)

private def rising (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => rising a j*(a+j)

lemma rising_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < rising a n := by
  induction n with
  | zero => simp [rising]
  | succ n ih => exact mul_pos ih (by positivity)

private noncomputable def betaWeight (a b : ℝ) (m j : ℕ) : ℝ :=
  rising a m * rising b j / rising (a+b) (m+j)

lemma betaWeight_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m j : ℕ) :
    0 < betaWeight a b m j :=
  div_pos (mul_pos (rising_pos ha _) (rising_pos hb _)) (rising_pos (add_pos ha hb) _)

lemma betaWeight_succ_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m j : ℕ) :
    betaWeight a b (m+1) j = betaWeight a b m j*(a+m)/(a+b+m+j) := by
  unfold betaWeight
  rw [show m+1+j=m+j+1 by omega]
  simp only [rising, Nat.cast_add]
  have hR := (rising_pos (add_pos ha hb) (m+j)).ne'
  have hD : a+b+(m:ℝ)+j ≠ 0 := by positivity
  have hD' : a+b+((m:ℝ)+j) ≠ 0 := by positivity
  field_simp
  ring

lemma betaWeight_succ_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m j : ℕ) :
    betaWeight a b m (j+1) = betaWeight a b m j*(b+j)/(a+b+m+j) := by
  unfold betaWeight
  rw [show m+(j+1)=m+j+1 by omega]
  simp only [rising, Nat.cast_add]
  have hR := (rising_pos (add_pos ha hb) (m+j)).ne'
  have hD : a+b+(m:ℝ)+j ≠ 0 := by positivity
  have hD' : a+b+((m:ℝ)+j) ≠ 0 := by positivity
  field_simp
  ring

lemma betaWeight_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m j : ℕ) :
    betaWeight a b m j - betaWeight a b (m+1) j = betaWeight a b m (j+1) := by
  rw [betaWeight_succ_left ha hb, betaWeight_succ_right ha hb, sub_eq_iff_eq_add, ← add_div]
  have hp : a+b+m+j ≠ 0 := by positivity
  apply (eq_div_iff hp).2
  ring

lemma differences_betaWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j m : ℕ) :
    differences j (fun k => betaWeight a b k 0) m = betaWeight a b m j := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih => simp only [differences, difference, ih]; exact betaWeight_difference ha hb m j

lemma completeMonotone_betaWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    CompleteMonotone (fun k => betaWeight a b k 0) := by
  intro j m
  rw [differences_betaWeight ha hb]
  exact (betaWeight_pos ha hb _ _).le

open OMA.A115257Cubic.ParentLemmas

private noncomputable def normalizedQ (n : ℕ) : ℝ :=
  (((Nat.centralBinom n)^2/(n+1) : ℕ) : ℝ)/(16:ℝ)^n

lemma normalizedQ_succ (n : ℕ) :
    normalizedQ (n+1) =
      (2*(n:ℝ)+1)^2/(4*((n:ℝ)+1)*((n:ℝ)+2))*normalizedQ n := by
  have h : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ) =
      2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have he := (eq_div_iff hn).mpr (by linarith only [h] :
    (Nat.centralBinom (n+1):ℝ)*((n:ℝ)+1) = 2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ))
  unfold normalizedQ
  rw [cQ_cast_real (n+1), cQ_cast_real n, he, pow_succ]
  push_cast
  field_simp
  ring

lemma normalizedQ_beta (n : ℕ) :
    normalizedQ n = betaWeight (1/2) (1/2) n 0 * betaWeight (1/2) (3/2) n 0 := by
  induction n with
  | zero => norm_num [normalizedQ, betaWeight, rising, Nat.centralBinom]
  | succ n ih =>
    rw [normalizedQ_succ, ih,
      betaWeight_succ_left (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (1/2:ℝ)),
      betaWeight_succ_left (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (3/2:ℝ))]
    push_cast
    have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
    have hn2 : (n:ℝ)+2 ≠ 0 := by positivity
    have he1 : (1/2:ℝ)+1/2+n+0 = (n:ℝ)+1 := by ring
    have he2 : (1/2:ℝ)+3/2+n+0 = (n:ℝ)+2 := by ring
    rw [he1, he2]
    field_simp
    ring

theorem normalizedQ_differences_nonnegative : CompleteMonotone normalizedQ := by
  have he : normalizedQ = (fun n => betaWeight (1/2) (1/2) n 0 * betaWeight (1/2) (3/2) n 0) :=
    funext normalizedQ_beta
  rw [he]
  exact completeMonotone_mul (completeMonotone_betaWeight (by norm_num) (by norm_num))
    (completeMonotone_betaWeight (by norm_num) (by norm_num))

lemma normalizedQ_differences_le (m j : ℕ) : differences j normalizedQ m ≤ normalizedQ m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change differences j normalizedQ m - differences j normalizedQ (m+1) ≤ normalizedQ m
    linarith [normalizedQ_differences_nonnegative j (m+1)]

end OMA.A115257Cubic

/- Finite alternating-sum bounds using nonnegative coefficient differences. -/

namespace OMA.A115257Cubic

open scoped BigOperators

private def altSum (t : ℝ) (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-t)^k * f k

private lemma altSum_succ (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    altSum t (m+1) f = altSum t m f + (-t)^m*f m := by
  simp only [altSum, Finset.sum_range_succ]

private lemma altSum_shift (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    altSum t m f + t*altSum t m (fun k => f (k+1)) = f 0-(-t)^m*f m := by
  induction m with
  | zero => simp [altSum]
  | succ m ih =>
    rw [altSum_succ, altSum_succ, pow_succ]
    linarith only [ih, show t*((-t)^m*f (m+1)) + ((-t)^m*(-t))*f (m+1)=0 by ring]

private lemma altSum_difference (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    altSum t m (difference f) = altSum t m f - altSum t m (fun k => f (k+1)) := by
  simp only [altSum, difference, mul_sub, Finset.sum_sub_distrib]

private lemma altSum_step (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    (1+t)*altSum t m f =
      (f 0-(-t)^m*f m)+t*altSum t m (difference f) := by
  rw [altSum_difference]
  linarith only [altSum_shift t m f]

/-- A finite expansion for the alternating sum. The remainder is another
alternating sum of higher differences. -/
theorem altSum_expansion {t : ℝ} (ht : 0 ≤ t) (m J : ℕ) (f : ℕ → ℝ) :
    (1+t)*altSum t m f =
      (∑ j ∈ Finset.range J, (t/(1+t))^j * (differences j f 0 - (-t)^m*differences j f m)) +
        (1+t)*((t/(1+t))^J * altSum t m (differences J f)) := by
  induction J with
  | zero => simp [differences]
  | succ J ih =>
    let q := t/(1+t)
    have hq : (1+t)*q = t := by dsimp [q]; field_simp
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    change (1+t)*(q^J*altSum t m (differences J f)) =
      q^J*(differences J f 0 - (-t)^m*differences J f m) +
        (1+t)*(q^(J+1)*altSum t m (difference (differences J f)))
    calc
      (1+t)*(q^J*altSum t m (differences J f)) =
          q^J*((1+t)*altSum t m (differences J f)) := by ring
      _ = q^J*((differences J f 0 - (-t)^m*differences J f m) +
          t*altSum t m (difference (differences J f))) := by rw [altSum_step]
      _ = q^J*(differences J f 0 - (-t)^m*differences J f m) +
          q^J*t*altSum t m (difference (differences J f)) := by ring
      _ = q^J*(differences J f 0 - (-t)^m*differences J f m) +
          q^J*((1+t)*q)*altSum t m (difference (differences J f)) := by rw [hq]
      _ = _ := by rw [pow_succ]; ring

lemma abs_altSum_le {t : ℝ} (ht : 1 ≤ t) (m : ℕ) {f : ℕ → ℝ}
    (hf : ∀ k, |f k| ≤ 1) : |altSum t m f| ≤ (m : ℝ)*t^m := by
  unfold altSum
  calc
    |∑ k ∈ Finset.range m, (-t)^k*f k| ≤
        ∑ k ∈ Finset.range m, |(-t)^k*f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, t^m := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by linarith : 0 ≤ t)]
      exact (mul_le_of_le_one_right (by positivity) (hf k)).trans
        (pow_le_pow_right₀ ht (Nat.le_of_lt (Finset.mem_range.mp hk)))
    _ = (m : ℝ)*t^m := by simp

lemma normalizedQ_pos (m : ℕ) : 0 < normalizedQ m := by
  unfold normalizedQ
  have hn := OMA.A115257Cubic.ParentLemmas.cQ_pos m
  exact div_pos (by exact_mod_cast hn) (by positivity)

lemma normalizedQ_le_one (m : ℕ) : normalizedQ m ≤ 1 := by
  induction m with
  | zero => norm_num [normalizedQ, Nat.centralBinom]
  | succ m ih =>
    exact (sub_nonneg.mp (normalizedQ_differences_nonnegative 1 m)).trans ih

/-- An algebraic error bound for evaluating the scaled polynomial at a negative input.
The bound does not use numerical integration. -/
theorem normalizedQ_altSum_error {t : ℝ} (ht : 1 ≤ t) {m : ℕ} (hm : Even m) (J : ℕ) :
    |(1+t)*altSum t m normalizedQ -
      (∑ j ∈ Finset.range J, (t/(1+t))^j *
        (differences j normalizedQ 0 - t^m*differences j normalizedQ m))| ≤
      (1+t)*(t/(1+t))^J*((m : ℝ)*t^m) := by
  rw [altSum_expansion (by linarith : 0≤t) m J normalizedQ]
  have hneg : (-t)^m = t^m := hm.neg_pow t
  simp only [hneg, add_sub_cancel_left, abs_mul]
  rw [abs_of_nonneg (by linarith : 0 ≤ 1+t),
    abs_of_nonneg (by positivity : 0 ≤ (t/(1+t))^J), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_altSum_le ht m (fun k => by
    rw [abs_of_nonneg (normalizedQ_differences_nonnegative J k)]
    exact (normalizedQ_differences_le k J).trans (normalizedQ_le_one k))) (by positivity)

end OMA.A115257Cubic

/- The second A115257 polynomial in odd degree has at most one negative root. -/

namespace OMA.A115257Cubic

open scoped BigOperators

private def series (n : ℕ) (x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, f i * x^i

private lemma series_pos {n : ℕ} {x : ℝ} {f : ℕ → ℝ} (hn : 0 < n)
    (hx : 0 ≤ x) (hf : ∀ i, 0 < f i) : 0 < series n x f := by
  unfold series
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hf i).le (pow_nonneg hx _)) ?_
  exact ⟨0, Finset.mem_range.mpr hn, by simpa using hf 0⟩

private lemma cross_power {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {i j : ℕ} (hij : i ≤ j) :
    x^j*y^i ≤ y^j*x^i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hp := pow_le_pow_left₀ hx hxy d
  rw [pow_add, pow_add]
  have h := mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg hx i) (pow_nonneg (hx.trans hxy) i))
  linarith only [h]

private lemma series_cross_le (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (a b : ℕ → ℝ) (h : ∀ i j, i ≤ j → b i*a j ≤ b j*a i) :
    series n x b*series n y a ≤ series n y b*series n x a := by
  let D (i j : ℕ) := b i*a j*(y^i*x^j-x^i*y^j)
  have hnn (i j : ℕ) : 0 ≤ D i j + D j i := by
    have he : D i j + D j i = (b i*a j-b j*a i)*(y^i*x^j-x^i*y^j) := by dsimp [D]; ring
    rw [he]
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h i j hij))
        (sub_nonpos.mpr (by simpa only [mul_comm] using cross_power hx hxy hij))
    · exact mul_nonneg (sub_nonneg.mpr (h j i hji))
        (sub_nonneg.mpr (by simpa only [mul_comm] using cross_power hx hxy hji))
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (D i j + D j i) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun i j => D j i)] at hsum
  have he : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, D i j) =
      series n y b*series n x a-series n x b*series n y a := by
    have expand (u v : ℝ) : series n u b * series n v a =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (b i*u^i)*(a j*v^j) := by
      unfold series
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    rw [expand y x, expand x y, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [D]
    ring
  rw [he] at hsum
  linarith

private noncomputable def ratio (k : ℕ) : ℝ := (2*(k:ℝ)+1)^2/(4*((k:ℝ)+1)*((k:ℝ)+2))

private lemma ratio_monotone : Monotone ratio := by
  apply monotone_nat_of_le_succ
  intro k
  unfold ratio
  push_cast
  have h1 : 0 < 4*((k:ℝ)+1)*((k:ℝ)+2) := by positivity
  have h2 : 0 < 4*((k:ℝ)+1+1)*((k:ℝ)+1+2) := by positivity
  apply (div_le_div_iff₀ h1 h2).mpr
  have hk : (0:ℝ) ≤ k := by positivity
  nlinarith [sq_nonneg (k:ℝ)]

private lemma even_odd_altSum (t : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    altSum t (2*n) f = series n (t^2) (fun i => f (2*i)) -
      t*series n (t^2) (fun i => f (2*i+1)) := by
  induction n with
  | zero => simp [altSum,series]
  | succ n ih =>
    have he : (-t)^(2*n) = (t^2)^n := by rw [pow_mul, neg_sq]
    unfold series at ih ⊢
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [altSum, Finset.sum_range_succ] at ih ⊢
    rw [ih, pow_succ (-t) (2*n), he]
    ring

/-- The alternating evaluation of the odd-degree polynomial has at most
one positive zero in its input magnitude. -/
theorem unique_positive_alternating_root {n : ℕ} (hn : 0 < n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (h1 : altSum s (2*n) normalizedQ = 0) (h2 : altSum t (2*n) normalizedQ = 0) :
    s = t := by
  let a := fun i : ℕ => normalizedQ (2*i)
  let b := fun i : ℕ => normalizedQ (2*i+1)
  have hbpos (i : ℕ) : 0 < b i := normalizedQ_pos _
  have hr (i j : ℕ) (hij : i ≤ j) : b i*a j ≤ b j*a i := by
    dsimp [a,b]
    rw [normalizedQ_succ (2*i), normalizedQ_succ (2*j)]
    change ratio _ * normalizedQ _ * normalizedQ _ ≤ ratio _ * normalizedQ _ * normalizedQ _
    have hh := mul_le_mul_of_nonneg_right (ratio_monotone (show 2*i ≤ 2*j by omega))
      (mul_nonneg (normalizedQ_pos (2*i)).le (normalizedQ_pos (2*j)).le)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
  have heS : series n (s^2) a = s*series n (s^2) b := by
    rw [even_odd_altSum] at h1
    exact sub_eq_zero.mp h1
  have heT : series n (t^2) a = t*series n (t^2) b := by
    rw [even_odd_altSum] at h2
    exact sub_eq_zero.mp h2
  have hBs := series_pos hn (sq_nonneg s) hbpos
  have hBt := series_pos hn (sq_nonneg t) hbpos
  rcases lt_trichotomy s t with hst | he | hts
  · have hcross := series_cross_le n (sq_nonneg s) (by nlinarith : s^2 ≤ t^2) a b hr
    rw [heS,heT] at hcross
    have hh := mul_lt_mul_of_pos_right hst (mul_pos hBs hBt)
    exfalso
    linarith only [hh,hcross]
  · exact he
  · have hcross := series_cross_le n (sq_nonneg t) (by nlinarith : t^2 ≤ s^2) a b hr
    rw [heS,heT] at hcross
    have hh := mul_lt_mul_of_pos_right hts (mul_pos hBs hBt)
    exfalso
    linarith only [hh,hcross]

/-- Every positive zero lies in a bracket with opposite endpoint signs. -/
theorem alternating_root_mem_bracket {n : ℕ} (hn : 0 < n) {s l r : ℝ} (hs : 0 < s)
    (hl : 0 < l) (hlr : l ≤ r) (hroot : altSum s (2*n) normalizedQ = 0)
    (hpos : 0 < altSum l (2*n) normalizedQ) (hneg : altSum r (2*n) normalizedQ < 0) :
    s ∈ Set.Icc l r := by
  have hcont : Continuous (fun t => altSum t (2*n) normalizedQ) := by unfold altSum; fun_prop
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' hlr hcont.continuousOn
    (show 0 ∈ Set.Icc (altSum r (2*n) normalizedQ) (altSum l (2*n) normalizedQ)
      from ⟨hneg.le,hpos.le⟩)
  have he := unique_positive_alternating_root hn hs (hl.trans_le ht.1) hroot hzero
  exact he ▸ ht

private lemma ratio_strict : StrictMono ratio := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold ratio
  push_cast
  have h1 : 0 < 4*((k:ℝ)+1)*((k:ℝ)+2) := by positivity
  have h2 : 0 < 4*((k:ℝ)+1+1)*((k:ℝ)+1+2) := by positivity
  apply (div_lt_div_iff₀ h1 h2).mpr
  have hk : (0:ℝ) ≤ k := by positivity
  nlinarith [sq_nonneg (k:ℝ)]

private lemma pair_formula (t : ℝ) (k : ℕ) :
    altSum t (2*k) normalizedQ =
      ∑ i ∈ Finset.range k, (1-t*ratio (2*i))*normalizedQ (2*i)*(t^2)^i := by
  rw [even_odd_altSum]
  unfold series
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [normalizedQ_succ (2*i)]
  change _ - t * (ratio (2*i)*normalizedQ (2*i)*(t^2)^i) = _
  ring

/-- Increasing the odd degree strictly decreases the magnitude of the negative root. -/
theorem positive_roots_strict_anti {j k : ℕ} (hj : 0 < j) (hjk : j < k)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hjs : altSum s (2*j) normalizedQ = 0)
    (hkt : altSum t (2*k) normalizedQ = 0) : t < s := by
  have hratio : 1 < s*ratio (2*j) := by
    by_contra! h
    rw [pair_formula] at hjs
    have hplus (i : ℕ) (hi : i ∈ Finset.range j) :
        0 < (1-s*ratio (2*i))*normalizedQ (2*i)*(s^2)^i := by
      have hlt := ratio_strict (show 2*i < 2*j by have := Finset.mem_range.mp hi; omega)
      have hst := mul_lt_mul_of_pos_left hlt hs
      exact mul_pos (mul_pos (sub_pos.mpr (hst.trans_le h)) (normalizedQ_pos _)) (by positivity)
    have he := Finset.sum_pos' (fun i hi => (hplus i hi).le)
      ⟨0,Finset.mem_range.mpr hj,hplus 0 (Finset.mem_range.mpr hj)⟩
    linarith
  have hneg : altSum s (2*k) normalizedQ < 0 := by
    rw [pair_formula] at hjs ⊢
    rw [Finset.sum_range_add_sum_Ico _ hjk.le |>.symm, hjs,zero_add]
    apply Finset.sum_neg'
    · intro i hi
      have hji := (Finset.mem_Ico.mp hi).1
      have hle := ratio_monotone (show 2*j ≤ 2*i by omega)
      have hst := hratio.trans_le (mul_le_mul_of_nonneg_left hle hs.le)
      exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hst)
        (normalizedQ_pos _)) (by positivity)).le
    · refine ⟨j,Finset.mem_Ico.mpr ⟨le_rfl,hjk⟩,?_⟩
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hratio)
        (normalizedQ_pos _)) (by positivity)
  have hcont : Continuous (fun x => altSum x (2*k) normalizedQ) := by unfold altSum; fun_prop
  have h0 : 0 < altSum 0 (2*k) normalizedQ := by
    rw [pair_formula]
    refine Finset.sum_pos' (fun i _ => ?_) ?_
    · simpa using mul_nonneg (normalizedQ_pos (2*i)).le
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 0) i)
    · exact ⟨0,Finset.mem_range.mpr (by omega),by simpa using normalizedQ_pos 0⟩
  obtain ⟨w,hw,hzero⟩ := intermediate_value_Icc' hs.le hcont.continuousOn
    (show 0 ∈ Set.Icc (altSum s (2*k) normalizedQ) (altSum 0 (2*k) normalizedQ) from ⟨hneg.le,h0.le⟩)
  change altSum w (2*k) normalizedQ = 0 at hzero
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 (by intro h; rw [← h] at hzero; linarith)
  have hws : w < s := lt_of_le_of_ne hw.2 (by intro h; rw [h] at hzero; linarith)
  rwa [unique_positive_alternating_root (by omega) hw0 ht hzero hkt] at hws


end OMA.A115257Cubic

/- Soundness of the exact scaled-integer intervals used in the cubic computation. -/

namespace OMA.A115257Cubic.Dyadic

private structure Interval where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

private def Contains (S : ℤ) (I : Interval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ (S : ℝ)*x ∧ (S : ℝ)*x ≤ (I.hi : ℝ)

private def ceilDiv (a b : ℤ) : ℤ := -((-a)/b)

lemma floor_le_ratio (a b : ℤ) (hb : 0 < b) : ((a/b : ℤ) : ℝ) ≤ (a : ℝ)/(b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)

lemma ratio_le_ceil (a b : ℤ) (hb : 0 < b) : (a : ℝ)/(b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have h := floor_le_ratio (-a) b hb
  rw [Int.cast_neg,neg_div] at h
  unfold ceilDiv
  rw [Int.cast_neg]
  linarith

private def add (I J : Interval) : Interval := ⟨I.lo+J.lo,I.hi+J.hi⟩

private def subtract (I J : Interval) : Interval := ⟨I.lo-J.hi,I.hi-J.lo⟩

private def mulPos (S : ℤ) (I J : Interval) : Interval :=
  ⟨(I.lo*J.lo)/S,ceilDiv (I.hi*J.hi) S⟩

private def divPos (S : ℤ) (I J : Interval) : Interval :=
  ⟨(I.lo*S)/J.hi,ceilDiv (I.hi*S) J.lo⟩

private def mulRatio (I : Interval) (p q : ℤ) : Interval :=
  ⟨(I.lo*p)/q,ceilDiv (I.hi*p) q⟩

lemma contains_add {S : ℤ} {I J : Interval} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (add I J) (x+y) := by
  unfold Contains add at *
  push_cast
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma contains_subtract {S : ℤ} {I J : Interval} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (subtract I J) (x-y) := by
  unfold Contains subtract at *
  push_cast
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma contains_mulPos {S : ℤ} (hS : 0 < S) {I J : Interval} {x y : ℝ}
    (hIl : 0 ≤ I.lo) (hJl : 0 ≤ J.lo)
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (mulPos S I J) (x*y) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hI : (0 : ℝ) ≤ I.lo := by exact_mod_cast hIl
  have hJ : (0 : ℝ) ≤ J.lo := by exact_mod_cast hJl
  have hxl := hx.1
  have hyl := hy.1
  have hxu := hx.2
  have hyu := hy.2
  have hx0 := hI.trans hxl
  have hy0 := hJ.trans hyl
  have hlo := mul_le_mul hxl hyl hJ hx0
  have hhi := mul_le_mul hxu hyu hy0 (hx0.trans hxu)
  constructor
  · exact (floor_le_ratio _ S hS).trans (by
      rw [Int.cast_mul]
      apply (div_le_iff₀ hSr).mpr
      nlinarith only [hlo])
  · apply le_trans _ (ratio_le_ceil _ S hS)
    rw [Int.cast_mul]
    apply (le_div_iff₀ hSr).mpr
    nlinarith only [hhi]

lemma contains_divPos {S : ℤ} (hS : 0 < S) {I J : Interval} {x y : ℝ}
    (hIl : 0 ≤ I.lo) (hJl : 0 < J.lo)
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (divPos S I J) (x/y) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hI : (0 : ℝ) ≤ I.lo := by exact_mod_cast hIl
  have hJ : (0 : ℝ) < J.lo := by exact_mod_cast hJl
  have hypos : 0 < y := pos_of_mul_pos_right (hJ.trans_le hy.1) hSr.le
  have hxnonneg : 0 ≤ x := nonneg_of_mul_nonneg_right (hI.trans hx.1) hSr
  have hJh : (0 : ℝ) < J.hi := (hJ.trans_le hy.1).trans_le hy.2
  have hJhint : 0 < J.hi := by exact_mod_cast hJh
  have hXL := mul_le_mul_of_nonneg_right hx.1 hypos.le
  have hYL := mul_le_mul_of_nonneg_left hy.2 hxnonneg
  have hXU := mul_le_mul_of_nonneg_right hx.2 hypos.le
  have hYU := mul_le_mul_of_nonneg_left hy.1 hxnonneg
  constructor
  · apply (floor_le_ratio _ _ hJhint).trans
    rw [Int.cast_mul]
    simp only [← mul_div_assoc]
    apply (div_le_div_iff₀ hJh hypos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hXL hSr.le,mul_le_mul_of_nonneg_left hYL hSr.le]
  · apply le_trans _ (ratio_le_ceil _ _ hJl)
    rw [Int.cast_mul]
    simp only [← mul_div_assoc]
    apply (div_le_div_iff₀ hypos hJ).mpr
    nlinarith [mul_le_mul_of_nonneg_left hXU hSr.le,mul_le_mul_of_nonneg_left hYU hSr.le]

lemma contains_mulRatio {S : ℤ} {I : Interval} {x : ℝ} {p q : ℤ}
    (hp : 0 ≤ p) (hq : 0 < q) (hx : Contains S I x) : Contains S (mulRatio I p q) (x*p/q) := by
  have hpr : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hl := mul_le_mul_of_nonneg_right hx.1 hpr
  have hu := mul_le_mul_of_nonneg_right hx.2 hpr
  constructor
  · apply (floor_le_ratio _ _ hq).trans
    rw [Int.cast_mul]
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [hl]) hqr.le
  · apply le_trans _ (ratio_le_ceil _ _ hq)
    rw [Int.cast_mul]
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [hu]) hqr.le

end OMA.A115257Cubic.Dyadic

/- Executable power and Horner rules for the positive quantities in the sign check. -/

namespace OMA.A115257Cubic.Dyadic

private def exactNat (S : ℤ) (n : ℕ) : Interval := ⟨S*n,S*n⟩

lemma contains_exactNat (S : ℤ) (n : ℕ) : Contains S (exactNat S n) n := by
  simp [Contains,exactNat,Int.cast_mul]

private def exactScaled (z : ℤ) : Interval := ⟨z,z⟩

lemma contains_exactScaled {S : ℤ} (hS : 0 < S) (z : ℤ) :
    Contains S (exactScaled z) ((z:ℝ)/(S:ℝ)) := by
  have hn : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  simp [Contains,exactScaled,mul_div_cancel₀,mul_comm (S:ℝ),hn]

private def clamp (I : Interval) : Interval := ⟨max 0 I.lo,I.hi⟩

lemma contains_clamp {S : ℤ} (hS : 0 < S) {I : Interval} {x : ℝ}
    (hx : Contains S I x) (h : 0 ≤ x) : Contains S (clamp I) x := by
  have hs : (0:ℝ) ≤ S := by exact_mod_cast hS.le
  exact ⟨by exact_mod_cast (max_le (mul_nonneg hs h) hx.1), hx.2⟩

private def mulNN (S : ℤ) (I J : Interval) : Interval := mulPos S (clamp I) (clamp J)

lemma contains_mulNN {S : ℤ} (hS : 0 < S) {I J : Interval} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    Contains S (mulNN S I J) (x*y) :=
  contains_mulPos hS (le_max_left _ _) (le_max_left _ _)
    (contains_clamp hS hx hx0) (contains_clamp hS hy hy0)

private def squarePower (S : ℤ) (I : Interval) (n : ℕ) : Interval :=
  if hz : n = 0 then exactNat S 1 else
    let P := squarePower S I (n/2)
    let Q := mulNN S P P
    if n%2 = 0 then Q else mulNN S I Q
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)

lemma contains_squarePower {S : ℤ} (hS : 0 < S) {I : Interval} {x : ℝ} (hx : Contains S I x)
    (hx0 : 0 ≤ x) (n : ℕ) : Contains S (squarePower S I n) (x^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [squarePower]
    by_cases hzero : n = 0
    · simpa [hzero] using contains_exactNat S 1
    · rw [dif_neg hzero]
      have hp := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hzero) (by decide))
      have hh : 0 ≤ x^(n/2) := pow_nonneg hx0 _
      have hsq := contains_mulNN hS hp hp hh hh
      by_cases h : n%2=0
      · rw [if_pos h]
        convert hsq using 1
        nth_rw 1 [show n=2*(n/2) by omega]
        rw [mul_comm 2, pow_mul, pow_two]
      · rw [if_neg h]
        have he := contains_mulNN hS hx hsq hx0 (mul_nonneg hh hh)
        convert he using 1
        nth_rw 1 [show n=2*(n/2)+1 by omega]
        rw [pow_add, mul_comm 2, pow_mul, pow_two, pow_one]
        ring

private def horner (S : ℤ) (T : Interval) : List Interval → Interval
  | [] => exactNat S 0
  | A::xs => add A (mulNN S T (horner S T xs))

private def realHorner (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::xs => a+t*realHorner t xs

lemma realHorner_nonnegative {t : ℝ} (ht : 0 ≤ t) (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ realHorner t xs := by
  induction xs with
  | nil => simp [realHorner]
  | cons a xs ih =>
    exact add_nonneg (h _ (List.mem_cons_self ..)) (mul_nonneg ht
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))))

lemma contains_horner {S : ℤ} (hS : 0 < S) {T : Interval} {t : ℝ} (ht : Contains S T t)
    (ht0 : 0 ≤ t) {xs : List Interval} {ys : List ℝ} (h : List.Forall₂ (Contains S) xs ys)
    (hy0 : ∀ y ∈ ys, 0 ≤ y) : Contains S (horner S T xs) (realHorner t ys) := by
  induction h with
  | nil => simpa [horner,realHorner] using contains_exactNat S 0
  | @cons x y xs ys hxy ht' ih =>
    have hn (y : ℝ) (hy : y ∈ ys) : 0 ≤ y := hy0 y (List.mem_cons_of_mem _ hy)
    exact contains_add hxy (contains_mulNN hS ht (ih hn) ht0 (realHorner_nonnegative ht0 ys hn))

private def normalizedCoeffInterval (S : ℤ) : ℕ → Interval
  | 0 => exactNat S 1
  | n+1 => mulRatio (normalizedCoeffInterval S n) ((2*(n:ℤ)+1)^2)
      (4*((n:ℤ)+1)*((n:ℤ)+2))

lemma normalizedCoeffInterval_sound (S : ℤ) (n : ℕ) :
    Contains S (normalizedCoeffInterval S n) (normalizedQ n) := by
  induction n with
  | zero =>
    have he : normalizedQ 0 = 1 := by norm_num [normalizedQ,Nat.centralBinom]
    simpa [normalizedCoeffInterval,he] using contains_exactNat S 1
  | succ n ih =>
    simp only [normalizedCoeffInterval]
    have he := contains_mulRatio
      (p := (2*(n:ℤ)+1)^2) (q := 4*((n:ℤ)+1)*((n:ℤ)+2)) (by positivity) (by positivity) ih
    rw [normalizedQ_succ]
    convert he using 1
    push_cast
    ring

end OMA.A115257Cubic.Dyadic

/- Computing all the required differences without expanding a binary recursion tree. -/

namespace OMA.A115257Cubic.Dyadic

private def differenceRow : List Interval → List Interval
  | [] => []
  | [_] => []
  | a::b::rest => subtract a b :: differenceRow (b::rest)

lemma length_differenceRow (xs : List Interval) : (differenceRow xs).length = xs.length-1 := by
  induction xs with
  | nil => simp [differenceRow]
  | cons a xs ih =>
    cases xs with
    | nil => simp [differenceRow]
    | cons b rest => simp [differenceRow,ih]

private def RowContains (S : ℤ) (xs : List Interval) (f : ℕ → ℝ) : Prop :=
  ∀ i (hi : i < xs.length), Contains S xs[i] (f i)

private lemma differenceRow_sound {S : ℤ} {xs : List Interval} {f : ℕ → ℝ}
    (h : RowContains S xs f) : RowContains S (differenceRow xs) (difference f) := by
  induction xs generalizing f with
  | nil => intro i hi; simp [differenceRow] at hi
  | cons a xs ih =>
    cases xs with
    | nil => intro i hi; simp [differenceRow] at hi
    | cons b rest =>
      intro i hi
      cases i with
      | zero =>
        have h0 := h 0 (by simp)
        have h1 := h 1 (by simp)
        exact contains_subtract h0 h1
      | succ i =>
        have htail : RowContains S (b::rest) (fun k => f (k+1)) := by
          intro k hk
          have hh := h (k+1) (by simpa using Nat.succ_lt_succ hk)
          simpa using hh
        have hil : i < (differenceRow (b::rest)).length := by
          simpa [differenceRow] using hi
        have hi' := ih htail i hil
        exact hi'

private def differenceHeads : ℕ → List Interval → List Interval
  | 0, _ => []
  | K+1, xs => xs.headD ⟨0,0⟩ :: differenceHeads K (differenceRow xs)

lemma differenceHeads_sound {S : ℤ} {xs : List Interval} {f : ℕ → ℝ}
    (h : RowContains S xs f) {K : ℕ} (hK : K ≤ xs.length) :
    List.Forall₂ (Contains S) (differenceHeads K xs)
      ((List.range K).map (fun j => differences j f 0)) := by
  induction K generalizing xs f with
  | zero => exact List.Forall₂.nil
  | succ K ih =>
    have hlt : 0 < xs.length := by omega
    have hK' : K ≤ (differenceRow xs).length := by rw [length_differenceRow]; omega
    have ht := ih (differenceRow_sound h) hK'
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have he : (fun j => differences j (difference f) 0) =
        (fun j => differences (j+1) f 0) := funext fun j => differences_difference f j 0
    rw [he] at ht
    have h0 : Contains S (xs.headD ⟨0,0⟩) (f 0) := by
      cases xs with
      | nil => simp at hlt
      | cons x xs => exact h 0 (by simp)
    exact List.Forall₂.cons h0 ht

private def normalizedRatioStep (n : ℕ) (I : Interval) : Interval :=
  mulRatio I ((2*(n:ℤ)+1)^2) (4*((n:ℤ)+1)*((n:ℤ)+2))

private lemma normalizedRatioStep_sound {S : ℤ} {I : Interval} {n : ℕ}
    (h : Contains S I (normalizedQ n)) : Contains S (normalizedRatioStep n I) (normalizedQ (n+1)) := by
  have he := contains_mulRatio
    (p := (2*(n:ℤ)+1)^2) (q := 4*((n:ℤ)+1)*((n:ℤ)+2)) (by positivity) (by positivity) h
  unfold normalizedRatioStep
  rw [normalizedQ_succ]
  convert he using 1
  push_cast
  ring

private def coefficientRow : ℕ → ℕ → Interval → List Interval
  | 0, _, _ => []
  | len+1, n, I => I :: coefficientRow len (n+1) (normalizedRatioStep n I)

lemma length_coefficientRow (len n : ℕ) (I : Interval) :
    (coefficientRow len n I).length = len := by
  induction len generalizing n I with
  | zero => rfl
  | succ len ih => simp [coefficientRow,ih]

lemma coefficientRow_sound {S : ℤ} (len : ℕ) {n : ℕ} {I : Interval}
    (h : Contains S I (normalizedQ n)) :
    RowContains S (coefficientRow len n I) (fun k => normalizedQ (n+k)) := by
  induction len generalizing n I with
  | zero => intro i hi; simp [coefficientRow] at hi
  | succ len ih =>
    intro i hi
    cases i with
    | zero => simpa [coefficientRow] using h
    | succ i =>
      have hlt : i < (coefficientRow len (n+1) (normalizedRatioStep n I)).length := by
        simpa [coefficientRow] using hi
      have h' := ih (normalizedRatioStep_sound h) i hlt
      simpa [coefficientRow, Nat.add_assoc, Nat.add_comm 1 i] using h'

end OMA.A115257Cubic.Dyadic

/- Bounds on the finite moment expansion after truncating its two sums at different orders. -/

namespace OMA.A115257Cubic

open scoped BigOperators

private noncomputable def momentPrefix (q : ℝ) (m J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, q^j*differences j normalizedQ m

lemma difference_antitone (m : ℕ) : Antitone (fun j => differences j normalizedQ m) := by
  apply antitone_nat_of_succ_le
  intro j
  change differences j normalizedQ m - differences j normalizedQ (m+1) ≤ differences j normalizedQ m
  exact sub_le_self _ (normalizedQ_differences_nonnegative j (m+1))

private lemma finite_geometric_le {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) (d : ℕ) :
    (∑ i ∈ Finset.range d, q^i) ≤ 1/(1-q) := by
  induction d with
  | zero => simp [hql.le]
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ']
    rw [← Finset.mul_sum]
    calc
      q*(∑ i ∈ Finset.range d, q^i)+1 ≤ q*(1/(1-q))+1 := by gcongr
      _ = 1/(1-q) := by
        have : 1-q ≠ 0 := by linarith
        field_simp
        ring

lemma momentPrefix_tail {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) (m : ℕ) {K J : ℕ}
    (hK : K ≤ J) :
    0 ≤ momentPrefix q m J - momentPrefix q m K ∧
      momentPrefix q m J - momentPrefix q m K ≤ q^K*differences K normalizedQ m/(1-q) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hK
  have he : momentPrefix q m (K+d) - momentPrefix q m K =
      ∑ i ∈ Finset.range d, q^(K+i)*differences (K+i) normalizedQ m := by
    unfold momentPrefix
    rw [Finset.sum_range_add,add_sub_cancel_left]
  rw [he]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg hq _) (normalizedQ_differences_nonnegative _ _)),?_⟩
  have hq0 : 0 ≤ q^K*differences K normalizedQ m :=
    mul_nonneg (pow_nonneg hq _) (normalizedQ_differences_nonnegative _ _)
  calc
    (∑ i ∈ Finset.range d, q^(K+i)*differences (K+i) normalizedQ m) ≤
        ∑ i ∈ Finset.range d, (q^K*differences K normalizedQ m)*q^i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_add]
      calc
        q^K*q^i*differences (K+i) normalizedQ m ≤ q^K*q^i*differences K normalizedQ m :=
          mul_le_mul_of_nonneg_left (difference_antitone m (show K ≤ K+i by omega))
            (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _))
        _ = _ := by ring
    _ = (q^K*differences K normalizedQ m)*(∑ i ∈ Finset.range d, q^i) := by rw [Finset.mul_sum]
    _ ≤ (q^K*differences K normalizedQ m)*(1/(1-q)) :=
      mul_le_mul_of_nonneg_left (finite_geometric_le hq hql d) hq0
    _ = _ := by ring

/-- The certificate can use a long initial sum and a short tail sum.
Both error terms are explicit and nonnegative for a positive input at least one. -/
theorem moment_sign_bounds {t : ℝ} (ht : 1 ≤ t) {m K J : ℕ} (hm : Even m) (hK : K ≤ J) :
    let q := t/(1+t)
    let p := momentPrefix q 0 J
    let b := momentPrefix q m K
    let tail := q^K*differences K normalizedQ m/(1-q)
    let error := (1+t)*q^J*((m:ℝ)*t^m)
    p-t^m*(b+tail)-error ≤ (1+t)*altSum t m normalizedQ ∧
      (1+t)*altSum t m normalizedQ ≤ p-t^m*b+error := by
  dsimp only
  let q := t/(1+t)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hql : q < 1 := by
    dsimp [q]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have herr := normalizedQ_altSum_error ht hm J
  change |(1+t)*altSum t m normalizedQ -
      (∑ j ∈ Finset.range J, q^j*(differences j normalizedQ 0-t^m*differences j normalizedQ m))| ≤
        (1+t)*q^J*((m:ℝ)*t^m) at herr
  have hs : (∑ j ∈ Finset.range J, q^j*(differences j normalizedQ 0-t^m*differences j normalizedQ m)) =
      momentPrefix q 0 J - t^m*momentPrefix q m J := by
    simp only [momentPrefix,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs] at herr
  have hlo := (abs_le.mp herr).1
  have hhi := (abs_le.mp herr).2
  obtain ⟨htail0,htail1⟩ := momentPrefix_tail hq hql m hK
  have hpow : 0 ≤ t^m := by positivity
  have hl := mul_le_mul_of_nonneg_left (sub_nonneg.mp htail0) hpow
  have hu : t^m*momentPrefix q m J ≤
      t^m*(momentPrefix q m K + q^K*differences K normalizedQ m/(1-q)) :=
    mul_le_mul_of_nonneg_left (by linarith only [htail1]) hpow
  change momentPrefix q 0 J - t^m*(momentPrefix q m K + q^K*differences K normalizedQ m/(1-q)) -
      (1+t)*q^J*((m:ℝ)*t^m) ≤ (1+t)*altSum t m normalizedQ ∧
    (1+t)*altSum t m normalizedQ ≤ momentPrefix q 0 J - t^m*momentPrefix q m K +
      (1+t)*q^J*((m:ℝ)*t^m)
  exact ⟨by linarith only [hlo,hu],by linarith only [hhi,hl]⟩

end OMA.A115257Cubic

/- An executable interval checker for the signs of the scaled polynomial. -/

namespace OMA.A115257Cubic.Dyadic

open scoped BigOperators

private def divNN (S : ℤ) (I J : Interval) : Interval := divPos S (clamp I) J

lemma contains_divNN {S : ℤ} (hS : 0 < S) {I J : Interval} {x y : ℝ}
    (hJ : 0 < J.lo) (hx : Contains S I x) (hx0 : 0 ≤ x) (hy : Contains S J y) :
    Contains S (divNN S I J) (x/y) :=
  contains_divPos hS (le_max_left _ _) hJ (contains_clamp hS hx hx0) hy

private lemma realHorner_range (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    realHorner q ((List.range n).map f) = ∑ j ∈ Finset.range n, q^j*f j := by
  induction n generalizing f with
  | zero => simp [realHorner]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,realHorner,ih,
      Finset.sum_range_succ',pow_zero,one_mul,Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [pow_succ',mul_assoc]

private def argumentRatio (S T : ℤ) : Interval :=
  divNN S (exactScaled T) (add (exactNat S 1) (exactScaled T))

private def oneMinusRatio (S T : ℤ) : Interval := subtract (exactNat S 1) (argumentRatio S T)

private def checkEnclosure (S T : ℤ) (m K J : ℕ) (base tail : List Interval)
    (last : Interval) : Interval :=
  let t := exactScaled T
  let p := add (exactNat S 1) t
  let q := argumentRatio S T
  let a := horner S q base
  let b := horner S q tail
  let tailError := divNN S (mulNN S (squarePower S q K) last) (oneMinusRatio S T)
  let tm := squarePower S t m
  let err := mulNN S p (mulNN S (squarePower S q J) (mulNN S (exactNat S m) tm))
  ⟨(subtract (subtract a (mulNN S tm (add b tailError))) err).lo,
    (add (subtract a (mulNN S tm b)) err).hi⟩

/-- The interval computed by `checkEnclosure` contains the scaled evaluation. -/
theorem checkEnclosure_sound {S T : ℤ} (hS : 0 < S) (ht : S ≤ T)
    {m K J : ℕ} (hm : Even m) (hK : K ≤ J) {base tail : List Interval} {last : Interval}
    (hbase : List.Forall₂ (Contains S) base ((List.range J).map (fun j => differences j normalizedQ 0)))
    (htail : List.Forall₂ (Contains S) tail ((List.range K).map (fun j => differences j normalizedQ m)))
    (hlast : Contains S last (differences K normalizedQ m))
    (hden : 0 < (oneMinusRatio S T).lo) :
    Contains S (checkEnclosure S T m K J base tail last)
      ((1+(T:ℝ)/(S:ℝ))*altSum ((T:ℝ)/(S:ℝ)) m normalizedQ) := by
  let t := (T:ℝ)/(S:ℝ)
  let q := t/(1+t)
  have hSr : (0:ℝ) < S := by exact_mod_cast hS
  have ht1 : 1 ≤ t := (le_div_iff₀ hSr).mpr (by simpa only [one_mul] using (show (S:ℝ) ≤ T by exact_mod_cast ht))
  have ht0 : 0 ≤ t := by linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hql : q < 1 := by
    dsimp [q]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have htI : Contains S (exactScaled T) t := contains_exactScaled hS T
  have hOne : Contains S (exactNat S 1) (1:ℝ) := by
    simpa only [Nat.cast_one] using contains_exactNat S 1
  have hpI : Contains S (add (exactNat S 1) (exactScaled T)) (1+t) :=
    contains_add hOne htI
  have hpLo : 0 < (add (exactNat S 1) (exactScaled T)).lo := by
    change 0 < S*1+T
    omega
  have hqI : Contains S (argumentRatio S T) q := contains_divNN hS hpLo htI ht0 hpI
  have hR : Contains S (oneMinusRatio S T) (1-q) :=
    contains_subtract hOne hqI
  have hA : Contains S (horner S (argumentRatio S T) base) (momentPrefix q 0 J) := by
    convert (contains_horner hS hqI hq hbase (fun y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact normalizedQ_differences_nonnegative i 0)) using 1
    exact (realHorner_range q J _).symm
  have hB : Contains S (horner S (argumentRatio S T) tail) (momentPrefix q m K) := by
    convert (contains_horner hS hqI hq htail (fun y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact normalizedQ_differences_nonnegative i m)) using 1
    exact (realHorner_range q K _).symm
  have hB0 : 0 ≤ momentPrefix q m K := Finset.sum_nonneg fun i _ =>
    mul_nonneg (pow_nonneg hq _) (normalizedQ_differences_nonnegative i m)
  have hl0 := normalizedQ_differences_nonnegative K m
  have htailI := contains_divNN hS hden
    (contains_mulNN hS (contains_squarePower hS hqI hq K) hlast (pow_nonneg hq _) hl0)
    (mul_nonneg (pow_nonneg hq _) hl0) hR
  have htail0 : 0 ≤ q^K*differences K normalizedQ m/(1-q) :=
    div_nonneg (mul_nonneg (pow_nonneg hq _) hl0) (sub_nonneg.mpr hql.le)
  have hpw := contains_squarePower hS htI ht0 m
  have hpw0 := pow_nonneg ht0 m
  have hpqJ := contains_squarePower hS hqI hq J
  have hmpw := contains_mulNN hS (contains_exactNat S m) hpw (by positivity) hpw0
  have herr := contains_mulNN hS hpI
    (contains_mulNN hS hpqJ hmpw (pow_nonneg hq _) (by positivity))
    (by linarith : 0 ≤ 1+t) (by positivity)
  have hLow := contains_subtract
    (contains_subtract hA
      (contains_mulNN hS hpw (contains_add hB htailI) hpw0 (add_nonneg hB0 htail0))) herr
  have hHigh := contains_add (contains_subtract hA (contains_mulNN hS hpw hB hpw0 hB0)) herr
  have htheory := moment_sign_bounds ht1 hm hK
  refine ⟨hLow.1.trans (mul_le_mul_of_nonneg_left ?_ hSr.le),
    (mul_le_mul_of_nonneg_left ?_ hSr.le).trans hHigh.2⟩
  · simpa only [mul_assoc] using htheory.1
  · simpa only [mul_assoc] using htheory.2

private lemma differences_shift_by (f : ℕ → ℝ) (k j i : ℕ) :
    differences j (fun i => f (k+i)) i = differences j f (k+i) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp only [differences,difference,ih,Nat.add_assoc]

private def momentRowFrom (m J : ℕ) (I : Interval) : List Interval :=
  differenceHeads J (coefficientRow J m I)

private def momentRow (S : ℤ) (m J : ℕ) : List Interval :=
  momentRowFrom m J (normalizedCoeffInterval S m)

lemma momentRowFrom_sound {S : ℤ} {m : ℕ} (J : ℕ) {I : Interval}
    (hI : Contains S I (normalizedQ m)) :
    List.Forall₂ (Contains S) (momentRowFrom m J I)
      ((List.range J).map (fun j => differences j normalizedQ m)) := by
  have h := differenceHeads_sound (coefficientRow_sound J hI)
    (by rw [length_coefficientRow])
  simpa only [momentRowFrom,differences_shift_by,Nat.add_zero] using h

lemma momentRow_sound (S : ℤ) (m J : ℕ) :
    List.Forall₂ (Contains S) (momentRow S m J)
      ((List.range J).map (fun j => differences j normalizedQ m)) :=
  momentRowFrom_sound J (normalizedCoeffInterval_sound S m)

private def momentAtFrom (m K : ℕ) (I : Interval) : Interval :=
  (momentRowFrom m (K+1) I)[K]?.getD ⟨0,0⟩

lemma momentAtFrom_sound {S : ℤ} {m : ℕ} (K : ℕ) {I : Interval}
    (hI : Contains S I (normalizedQ m)) :
    Contains S (momentAtFrom m K I) (differences K normalizedQ m) := by
  have h := momentRowFrom_sound (K+1) hI
  have hr : K < ((List.range (K+1)).map (fun j => differences j normalizedQ m)).length := by simp
  have hl : K < (momentRowFrom m (K+1) I).length := h.length_eq.symm ▸ hr
  have hh := h.get hl hr
  simpa [momentAtFrom,List.getElem?_eq_getElem hl] using hh

private def certifiedSignFrom (S T : ℤ) (m K J : ℕ) (base : List Interval) (start : Interval)
    (positive : Bool) : Bool :=
  let I := checkEnclosure S T m K J base (momentRowFrom m K start) (momentAtFrom m K start)
  decide (S ≤ T) && decide (0 < (oneMinusRatio S T).lo) &&
    (if positive then decide (0 < I.lo) else decide (I.hi < 0))

lemma certifiedSignFrom_pos {S T : ℤ} (hS : 0 < S) {m K J : ℕ} (hm : Even m) (hK : K ≤ J)
    {base : List Interval}
    (hbase : List.Forall₂ (Contains S) base ((List.range J).map (fun j => differences j normalizedQ 0)))
    {start : Interval} (hstart : Contains S start (normalizedQ m))
    (h : certifiedSignFrom S T m K J base start true = true) :
    0 < altSum ((T:ℝ)/(S:ℝ)) m normalizedQ := by
  simp only [certifiedSignFrom,if_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have hI := checkEnclosure_sound hS h.1.1 hm hK hbase (momentRowFrom_sound K hstart) (momentAtFrom_sound K hstart) h.1.2
  have hSr : (0:ℝ) < S := by exact_mod_cast hS
  have hTr : (0:ℝ) < T := by exact_mod_cast (hS.trans_le h.1.1)
  have hb : (0:ℝ) < (1+(T:ℝ)/(S:ℝ)) := by positivity
  apply (mul_pos_iff_of_pos_left hb).mp
  apply (mul_pos_iff_of_pos_left hSr).mp
  refine lt_of_lt_of_le ?_ hI.1
  exact_mod_cast h.2

lemma certifiedSignFrom_neg {S T : ℤ} (hS : 0 < S) {m K J : ℕ} (hm : Even m) (hK : K ≤ J)
    {base : List Interval}
    (hbase : List.Forall₂ (Contains S) base ((List.range J).map (fun j => differences j normalizedQ 0)))
    {start : Interval} (hstart : Contains S start (normalizedQ m))
    (h : certifiedSignFrom S T m K J base start false = true) :
    altSum ((T:ℝ)/(S:ℝ)) m normalizedQ < 0 := by
  simp only [certifiedSignFrom,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at h
  have hI := checkEnclosure_sound hS h.1.1 hm hK hbase (momentRowFrom_sound K hstart) (momentAtFrom_sound K hstart) h.1.2
  have hSr : (0:ℝ) < S := by exact_mod_cast hS
  have hTr : (0:ℝ) < T := by exact_mod_cast (hS.trans_le h.1.1)
  have hb : (0:ℝ) < (1+(T:ℝ)/(S:ℝ)) := by positivity
  by_contra! hnonneg
  have he : (0:ℝ) ≤ (S:ℝ)*((1+(T:ℝ)/(S:ℝ))*altSum ((T:ℝ)/(S:ℝ)) m normalizedQ) :=
    mul_nonneg hSr.le (mul_nonneg hb.le hnonneg)
  have hlt : (↑(checkEnclosure S T m K J base (momentRowFrom m K start) (momentAtFrom m K start)).hi:ℝ) < 0 := by
    exact_mod_cast h.2
  exact (not_lt_of_ge (he.trans hI.2)) hlt

end OMA.A115257Cubic.Dyadic

/- Replaying a rounded coefficient recurrence in bounded blocks. -/

namespace OMA.A115257Cubic.Dyadic

/-- Advance a rounded coefficient interval by a fixed number of steps. -/
private def advanceCoeff : ℕ → ℕ → Interval → Interval
  | 0, _, I => I
  | steps + 1, n, I => advanceCoeff steps (n+1) (normalizedRatioStep n I)

theorem advanceCoeff_sound {S : ℤ} (steps : ℕ) {n : ℕ} {I : Interval}
    (h : Contains S I (normalizedQ n)) :
    Contains S (advanceCoeff steps n I) (normalizedQ (n+steps)) := by
  induction steps generalizing n I with
  | zero => simpa [advanceCoeff] using h
  | succ steps ih =>
    have hn := coefficientRow_sound 2 h 1 (by simp [length_coefficientRow])
    have h' : Contains S (normalizedRatioStep n I) (normalizedQ (n+1)) := by
      simpa [coefficientRow] using hn
    simpa [advanceCoeff, Nat.add_assoc, Nat.add_comm 1 steps] using ih h'

theorem advanceCoeff_check {S : ℤ} {n steps : ℕ} {I J : Interval}
    (h : Contains S I (normalizedQ n)) (hcheck : advanceCoeff steps n I = J) :
    Contains S J (normalizedQ (n+steps)) :=
  hcheck ▸ advanceCoeff_sound steps h

lemma startCoeff_sound (S : ℤ) : Contains S (exactNat S 1) (normalizedQ 0) :=
  normalizedCoeffInterval_sound S 0

end OMA.A115257Cubic.Dyadic

/- Rational comparison sequences for the normalized A115257 coefficients. -/

namespace OMA.A115257Cubic.Dyadic


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def approxPoly {R : Type*} [Ring R] (x : R) : R :=
  (-42782455*x^1) +
      42672332*x^2 +
      (-42692992*x^3) +
      42768896*x^4 +
      (-42741760*x^5) +
      42647552*x^6 +
      (-42729472*x^7) +
      42991616*x^8 +
      (-41943040*x^9) +
      33554432*x^10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def approxPlus {R : Type*} [Ring R] (x : R) : R := approxPoly x + 67108864
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def approxMinus {R : Type*} [Ring R] (x : R) : R := approxPoly x - 67108864

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma approxMinus_pos (x : ℝ) (hx : 128 ≤ x) : 0 < approxMinus x := by
  let z := x-128
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  have he : approxMinus x =
      39230298998822691268616488064 +
      3067841577549624467151650057*z^1 +
      107958561353135749601485004*z^2 +
      2251322969201570711375488*z^3 +
      30809749614136460089856*z^4 +
      289122619566736003072*z^5 +
      1884142809603817472*z^6 +
      8419554270380032*z^7 +
      24690736234496*z^8 +
      42907729920*z^9 +
      33554432*z^10 := by
    dsimp [approxMinus,approxPoly,z]
    ring
  rw [he]
  positivity

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma approxPlus_pos (x : ℝ) (hx : 128 ≤ x) : 0 < approxPlus x := by
  have h := approxMinus_pos x hx
  unfold approxMinus at h
  unfold approxPlus
  linarith only [h]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma deltaPlus (x : ℝ) (hx : 128 ≤ x) :
    4*(x+1)*(x+2)*x^12*approxPlus (x+1) - (2*x+1)^2*(x+1)^12*approxPlus x ≤ 0 := by
  let z := x-128
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  have he : 4*(x+1)*(x+2)*x^12*approxPlus (x+1) - (2*x+1)^2*(x+1)^12*approxPlus x =
      -(2591946554855549155013205077355627648 +
      261745685744329077609287711550672137*z^1 +
      12199456167723969062886296682777180*z^2 +
      347473055299188882284359248391526*z^3 +
      6747919741162244755904178515004*z^4 +
      94351912523232173236860854159*z^5 +
      977231050811550495472969848*z^6 +
      7591097731029914460571944*z^7 +
      44225492119490538935112*z^8 +
      190856296528220587671*z^9 +
      593024032613647852*z^10 +
      1256337005339646*z^11 +
      1626520947748*z^12 +
      971897645*z^13) := by
    dsimp [approxPlus,approxPoly,z]
    ring
  rw [he]
  exact neg_nonpos.mpr (by positivity)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma deltaMinus (x : ℝ) (hx : 128 ≤ x) :
    0 ≤ 4*(x+1)*(x+2)*x^12*approxMinus (x+1) - (2*x+1)^2*(x+1)^12*approxMinus x := by
  let z := x-128
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  have he : 4*(x+1)*(x+2)*x^12*approxMinus (x+1) - (2*x+1)^2*(x+1)^12*approxMinus x =
      11516075499645109511487851268221729664 +
      1164536741103743417217020698634941175*z^1 +
      54351384004075060491783898666612132*z^2 +
      1550204601708653210883252481282714*z^3 +
      30146495652179962785589884523460*z^4 +
      422102539973504046630485254257*z^5 +
      4377903118614828272222115720*z^6 +
      34054649089552865233516248*z^7 +
      198677530652520872766648*z^8 +
      858594586453474998633*z^9 +
      2671534891028134420*z^10 +
      5667649028889602*z^11 +
      7347947434972*z^12 +
      4396811475*z^13 := by
    dsimp [approxMinus,approxPoly,z]
    ring
  rw [he]
  positivity

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def Bplus (x : ℝ) : ℝ := approxPlus x / x^12
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def Bminus (x : ℝ) : ℝ := approxMinus x / x^12
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def R (x : ℝ) : ℝ := (2*x+1)^2/(4*(x+1)*(x+2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma plus_step (x : ℝ) (hx : 128 ≤ x) : Bplus (x+1) ≤ R x * Bplus x := by
  have h0 : 0 < x := by linarith
  unfold Bplus R
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := deltaPlus x hx
  linarith only [h]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma minus_step (x : ℝ) (hx : 128 ≤ x) : R x * Bminus x ≤ Bminus (x+1) := by
  have h0 : 0 < x := by linarith
  unfold Bminus R
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := deltaMinus x hx
  linarith only [h]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma Bplus_pos (x : ℝ) (hx : 128 ≤ x) : 0 < Bplus x := by
  have h0 : 0 < x := by linarith
  exact div_pos (approxPlus_pos x hx) (by positivity)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma Bminus_pos (x : ℝ) (hx : 128 ≤ x) : 0 < Bminus x := by
  have h0 : 0 < x := by linarith
  exact div_pos (approxMinus_pos x hx) (by positivity)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma comparison (n : ℕ) (hn : 128 ≤ n) :
    normalizedQ 128 * Bplus n ≤ normalizedQ n * Bplus 128 ∧
      normalizedQ n * Bminus 128 ≤ normalizedQ 128 * Bminus n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ n hn ih =>
    have hnr : (128:ℝ) ≤ n := by exact_mod_cast hn
    have hR : 0 ≤ R n := by
      unfold R
      positivity
    push_cast
    rw [normalizedQ_succ n]
    change _ ≤ (R n * normalizedQ n) * Bplus 128 ∧
      (R n * normalizedQ n) * Bminus 128 ≤ _
    constructor
    · calc
        _ ≤ normalizedQ 128 * (R n * Bplus n) :=
          mul_le_mul_of_nonneg_left (plus_step n hnr) (normalizedQ_pos _).le
        _ = R n * (normalizedQ 128 * Bplus n) := by ring
        _ ≤ R n * (normalizedQ n * Bplus 128) := mul_le_mul_of_nonneg_left ih.1 hR
        _ = _ := by ring
    · calc
        _ = R n * (normalizedQ n * Bminus 128) := by ring
        _ ≤ R n * (normalizedQ 128 * Bminus n) := mul_le_mul_of_nonneg_left ih.2 hR
        _ = normalizedQ 128 * (R n * Bminus n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (minus_step n hnr) (normalizedQ_pos _).le

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def approxCoeff (n : ℕ) (A : Interval) : Interval :=
  let p := (128:ℤ)^12
  let q := (n:ℤ)^12
  ⟨(mulRatio A (approxPlus (n:ℤ)*p) (q*approxPlus (128:ℤ))).lo,
   (mulRatio A (approxMinus (n:ℤ)*p) (q*approxMinus (128:ℤ))).hi⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma approxCoeff_sound {S : ℤ} (hS : 0 < S) {n : ℕ} (hn : 128 ≤ n)
    {A : Interval} (hA : Contains S A (normalizedQ 128)) :
    Contains S (approxCoeff n A) (normalizedQ n) := by
  have hnr : (128:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hS0 : (0:ℝ) ≤ S := by exact_mod_cast hS.le
  have hP := Bplus_pos 128 le_rfl
  have hM := Bminus_pos 128 le_rfl
  have hcmp := comparison n hn
  have hlo := (div_le_iff₀ hP).mpr hcmp.1
  have hhi := (le_div_iff₀ hM).mpr hcmp.2
  have hpn : (0:ℤ) ≤ approxPlus (n:ℤ) * (128:ℤ)^12 := by
    have h := (approxPlus_pos n hnr).le
    have hh : (0:ℤ) ≤ approxPlus (n:ℤ) := by
      unfold approxPlus approxPoly at *
      exact_mod_cast h
    positivity
  have hpd : (0:ℤ) < (n:ℤ)^12 * approxPlus (128:ℤ) := by
    have h : (0:ℤ) < approxPlus (128:ℤ) := by decide
    positivity
  have hmn : (0:ℤ) ≤ approxMinus (n:ℤ) * (128:ℤ)^12 := by
    have h := (approxMinus_pos n hnr).le
    have hh : (0:ℤ) ≤ approxMinus (n:ℤ) := by
      unfold approxMinus approxPoly at *
      exact_mod_cast h
    positivity
  have hmd : (0:ℤ) < (n:ℤ)^12 * approxMinus (128:ℤ) := by
    have h : (0:ℤ) < approxMinus (128:ℤ) := by decide
    positivity
  have hplus := contains_mulRatio hpn hpd hA
  have hminus := contains_mulRatio hmn hmd hA
  have ep : normalizedQ 128 * Bplus n / Bplus 128 =
      normalizedQ 128 * ((approxPlus (n:ℤ)*(128:ℤ)^12 : ℤ):ℝ) /
        (((n:ℤ)^12*approxPlus (128:ℤ) : ℤ):ℝ) := by
    unfold Bplus approxPlus approxPoly
    push_cast
    field_simp
    <;> ring
  have em : normalizedQ 128 * Bminus n / Bminus 128 =
      normalizedQ 128 * ((approxMinus (n:ℤ)*(128:ℤ)^12 : ℤ):ℝ) /
        (((n:ℤ)^12*approxMinus (128:ℤ) : ℤ):ℝ) := by
    unfold Bminus approxMinus approxPoly
    push_cast
    field_simp
    <;> ring
  rw [ep] at hlo
  rw [em] at hhi
  exact ⟨hplus.1.trans (mul_le_mul_of_nonneg_left hlo hS0),
    (mul_le_mul_of_nonneg_left hhi hS0).trans hminus.2⟩

end OMA.A115257Cubic.Dyadic

/- Direct signed Horner evaluation at the small odd degrees. -/

namespace OMA.A115257Cubic.Dyadic

open scoped BigOperators

private def signedHorner (S T : ℤ) : List Interval → Interval
  | [] => exactNat S 0
  | a::xs => subtract a (mulRatio (signedHorner S T xs) T S)

private def realSignedHorner (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::xs => a-t*realSignedHorner t xs

lemma contains_signedHorner {S T : ℤ} (hS : 0 < S) (hT : 0 ≤ T)
    {xs : List Interval} {ys : List ℝ} (h : List.Forall₂ (Contains S) xs ys) :
    Contains S (signedHorner S T xs) (realSignedHorner ((T:ℝ)/(S:ℝ)) ys) := by
  induction h with
  | nil => simpa [signedHorner,realSignedHorner] using contains_exactNat S 0
  | cons hhd htl ih =>
    simp only [signedHorner,realSignedHorner]
    convert contains_subtract hhd (contains_mulRatio hT hS ih) using 1
    ring

lemma realSignedHorner_altSum (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    realSignedHorner t ((List.range m).map f) = altSum t m f := by
  induction m generalizing f with
  | zero => simp [altSum,realSignedHorner]
  | succ m ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,realSignedHorner,ih]
    unfold altSum
    rw [Finset.sum_range_succ',pow_zero,one_mul]
    rw [show f 0 - t * ∑ x ∈ Finset.range m, (-t)^x * (f ∘ Nat.succ) x =
        (-t) * ∑ x ∈ Finset.range m, (-t)^x * (f ∘ Nat.succ) x + f 0 by ring,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [pow_succ',mul_assoc]

private def smallSign (S T : ℤ) (xs : List Interval) (positive : Bool) : Bool :=
  let I := signedHorner S T xs
  if positive then decide (0 < I.lo) else decide (I.hi < 0)

lemma small_sign_pos {S T : ℤ} (hS : 0 < S) (hT : 0 ≤ T)
    {m : ℕ} {xs : List Interval}
    (h : List.Forall₂ (Contains S) xs ((List.range m).map normalizedQ))
    (hc : smallSign S T xs true = true) :
    0 < altSum ((T:ℝ)/(S:ℝ)) m normalizedQ := by
  have hI := contains_signedHorner hS hT h
  rw [realSignedHorner_altSum] at hI
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  apply (mul_pos_iff_of_pos_left hS').mp
  refine lt_of_lt_of_le ?_ hI.1
  simp only [smallSign,if_true,decide_eq_true_eq] at hc
  exact_mod_cast hc

lemma small_sign_neg {S T : ℤ} (hS : 0 < S) (hT : 0 ≤ T)
    {m : ℕ} {xs : List Interval}
    (h : List.Forall₂ (Contains S) xs ((List.range m).map normalizedQ))
    (hc : smallSign S T xs false = true) :
    altSum ((T:ℝ)/(S:ℝ)) m normalizedQ < 0 := by
  have hI := contains_signedHorner hS hT h
  rw [realSignedHorner_altSum] at hI
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  simp only [smallSign,Bool.false_eq_true,if_false,decide_eq_true_eq] at hc
  by_contra! hb
  have hh := (mul_nonneg hS'.le hb).trans hI.2
  have hn : ((signedHorner S T xs).hi:ℝ) < 0 := by exact_mod_cast hc
  exact (not_lt_of_ge hh) hn

end OMA.A115257Cubic.Dyadic

/- A fixed list of rounded coefficients for direct evaluations. -/

namespace OMA.A115257Cubic.Dyadic


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma take_coefficientRow {m N k : ℕ} (h : m ≤ N) (I : Interval) :
    (coefficientRow N k I).take m = coefficientRow m k I := by
  induction m generalizing N k I with
  | zero => rfl
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N =>
      simp only [coefficientRow,List.take_succ_cons]
      rw [ih (by omega)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def smallBase : List Interval := [
  ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
  ⟨182687704666362864775460604089535377456991567872, 182687704666362864775460604089535377456991567872⟩,
  ⟨68507889249886074290797726533575766546371837952, 68507889249886074290797726533575766546371837952⟩,
  ⟨35681192317648997026457149236237378409568665600, 35681192317648997026457149236237378409568665600⟩,
  ⟨21854730294560010678705003907195394275860807680, 21854730294560010678705003907195394275860807680⟩,
  ⟨14751942948828007208125877637356891136206045184, 14751942948828007208125877637356891136206045184⟩,
  ⟨10624911290524933762995423774524903735005544448, 10624911290524933762995423774524903735005544448⟩,
  ⟨8016116107583543776545654544172806835785433088, 8016116107583543776545654544172806835785433088⟩,
  ⟨6262590709049643575426292612635005340457369600, 6262590709049643575426292612635005340457369600⟩,
  ⟨5027468652542630536939440458476434842756055040, 5027468652542630536939440458476434842756055040⟩,
  ⟨4124809508108840054170768194340893132352126976, 4124809508108840054170768194340893132352126976⟩,
  ⟨3445153395977269817972175707773359604862287872, 3445153395977269817972175707773359604862287872⟩,
  ⟨2920650875756371368120642547134787229122035712, 2920650875756371368120642547134787229122035712⟩,
  ⟨2507426919433697946532145043900057717309440000, 2507426919433697946532145043900057717309440000⟩,
  ⟨2176088362222816432168968734527550090379264000, 2176088362222816432168968734527550090379264000⟩,
  ⟨1906344075655613145264690318476739193759334400, 1906344075655613145264690318476739193759334400⟩,
  ⟨1683820456530371537315595033139840409193676800, 1683820456530371537315595033139840409193676800⟩,
  ⟨1498104965001286441288139698602358011120844800, 1498104965001286441288139698602358011120844800⟩,
  ⟨1341504811496035007732435037125649534812160000, 1341504811496035007732435037125649534812160000⟩,
  ⟨1208236899301363108937962872253298824445952000, 1208236899301363108937962872253298824445952000⟩,
  ⟨1093885907046055528984905671843611614275174400, 1093885907046055528984905671843611614275174400⟩,
  ⟨995033663281612199255209109507094763850956800, 995033663281612199255209109507094763850956800⟩,
  ⟨909000614331868061473755752706827182984396800, 909000614331868061473755752706827182984396800⟩,
  ⟨833662248198384431378784148202592864829440000, 833662248198384431378784148202592864829440000⟩,
  ⟨767316627612596337048222576408136516003430400, 767316627612596337048222576408136516003430400⟩,
  ⟨708587393422247617404916309983052221124706304, 708587393422247617404916309983052221124706304⟩,
  ⟨656351784291761414839810299952250294567436288, 656351784291761414839810299952250294567436288⟩,
  ⟨609686561532922557633937543837920329841246208, 609686561532922557633937543837920329841246208⟩,
  ⟨567826923841468822919538506807176415569510400, 567826923841468822919538506807176415569510400⟩,
  ⟨530134964241647185536086381786355222467051520, 530134964241647185536086381786355222467051520⟩,
  ⟨496075217883111250766429219085565196077367296, 496075217883111250766429219085565196077367296⟩,
  ⟨465195535721536533291805222837043370615898112, 465195535721536533291805222837043370615898112⟩,
  ⟨437111998408801728370069822310659360315932672, 437111998408801728370069822310659360315932672⟩,
  ⟨411496923635736921203998440120885872846438400, 411496923635736921203998440120885872846438400⟩,
  ⟨388069262647231730942174159181230395631861760, 388069262647231730942174159181230395631861760⟩,
  ⟨366586857036402831550732375369412284445097984, 366586857036402831550732375369412284445097984⟩,
  ⟨346840155090185186532890747792268642246197248, 346840155090185186532890747792268642246197248⟩,
  ⟨328647081521265444351666926562055404432785408, 328647081521265444351666926562055404432785408⟩,
  ⟨311848824824075257165675853898711479408640000, 311848824824075257165675853898711479408640000⟩,
  ⟨296306359356080480726809637462413519457344000, 296306359356080480726809637462413519457344000⟩,
  ⟨281897559259344250032929717591908959593488400, 281897559259344250032929717591908959593488400⟩,
  ⟨268514791855481652797045859047693769438571050, 268514791855481652797045859047693769438571050⟩,
  ⟨256062901590865601622210537511013618170309518, 256062901590865601622210537511013618170309519⟩,
  ⟨244457513741279594571943860137034010475751356, 244457513741279594571943860137034010475751358⟩,
  ⟨233623601200472885267050893608233639556939648, 233623601200472885267050893608233639556939651⟩,
  ⟨223494268732964459444481899549615780064072337, 223494268732964459444481899549615780064072341⟩,
  ⟨214009717781877739206724631148284953134896279, 214009717781877739206724631148284953134896284⟩,
  ⟨205116361823521782623998374867189335069117676, 205116361823521782623998374867189335069117682⟩,
  ⟨196766067756939210053314767557013578762626171, 196766067756939210053314767557013578762626178⟩,
  ⟨188915503216840921162412106933055179854852004, 188915503216840921162412106933055179854852012⟩,
  ⟨181525573238064496893411868632438609584059263, 181525573238064496893411868632438609584059272⟩,
  ⟨174560932560472844344805285814433093548924259, 174560932560472844344805285814433093548924268⟩,
  ⟨167989562185600181935235783491048683731906518, 167989562185600181935235783491048683731906528⟩,
  ⟨161782400689748602885742008472118425763825066, 161782400689748602885742008472118425763825077⟩,
  ⟨155913022348226578656469718434114802741585284, 155913022348226578656469718434114802741585296⟩,
  ⟨150357355399292206251421812071081004169868081, 150357355399292206251421812071081004169868093⟩,
  ⟨145093434827277512000608407466148891946815838, 145093434827277512000608407466148891946815851⟩,
  ⟨140101184914511989620067207723476648613800017, 140101184914511989620067207723476648613800031⟩,
  ⟨135362227534659633454514086947909020888187114, 135362227534659633454514086947909020888187129⟩,
  ⟨130859712762849980392573681937141708117118178, 130859712762849980392573681937141708117118193⟩,
  ⟨126578168882152907946669119529498888568750718, 126578168882152907946669119529498888568750733⟩,
  ⟨122503369288974135724959186874100557081906349, 122503369288974135724959186874100557081906365⟩,
  ⟨118622214155970922899571655031891150031500329, 118622214155970922899571655031891150031500346⟩,
  ⟨114922625011597573803683476554644048812139920, 114922625011597573803683476554644048812139938⟩,
  ⟨111393450649763056963918917869582563899699805, 111393450649763056963918917869582563899699824⟩,
  ⟨108024382998992251220080111437513021320215877, 108024382998992251220080111437513021320215896⟩,
  ⟨104805881764230326955438421097872057828823194, 104805881764230326955438421097872057828823213⟩,
  ⟨101729106811208859389527558757696380099542003, 101729106811208859389527558757696380099542023⟩,
  ⟨98785857397393513553609322163204205419552056, 98785857397393513553609322163204205419552077⟩,
  ⟨95968517468513398337872327519729799768093816, 95968517468513398337872327519729799768093838⟩,
  ⟨93270006338488298253824509054763554392320956, 93270006338488298253824509054763554392320979⟩,
  ⟨90683734155686906180765114657558403016125436, 90683734155686906180765114657558403016125459⟩,
  ⟨88203561631927394619980300115696907499845369, 88203561631927394619980300115696907499845392⟩,
  ⟨85823763574198142904715189278624929664209963, 85823763574198142904715189278624929664209986⟩,
  ⟨83538995814182327478738311942423698428554643, 83538995814182327478738311942423698428554667⟩,
  ⟨81344265178537800541906546641831075825102703, 81344265178537800541906546641831075825102727⟩,
  ⟨79234902184545471213090019223359123371845810, 79234902184545471213090019223359123371845834⟩,
  ⟨77206536182068970014453224275708196762052054, 77206536182068970014453224275708196762052079⟩,
  ⟨75255072694506937869086283399216546056811935, 75255072694506937869086283399216546056811961⟩,
  ⟨73376672739197053462622935107092114072561605, 73376672739197053462622935107092114072561631⟩,
  ⟨71567733932084903880731883581882551538133870, 71567733932084903880731883581882551538133897⟩,
  ⟨69824873202859560128442154257978681813458598, 69824873202859560128442154257978681813458625⟩,
  ⟨68144910965573598775072715121959873534446866, 68144910965573598775072715121959873534446893⟩,
  ⟨66524856606344708356689424454796240568535424, 66524856606344708356689424454796240568535452⟩,
  ⟨64961895164367912162454879503494830294673824, 64961895164367912162454879503494830294673853⟩,
  ⟨63453375095400545118737134524600405199937725, 63453375095400545118737134524600405199937754⟩,
  ⟨61996797018330905500434126925749814503186949, 61996797018330905500434126925749814503186978⟩,
  ⟨60589803355591224879914217109481654854554669, 60589803355591224879914217109481654854554698⟩,
  ⟨59230168787186582671966703874421465778879492, 59230168787186582671966703874421465778879521⟩,
  ⟨57915791446122610753122498928893573701202110, 57915791446122610753122498928893573701202139⟩,
  ⟨56644684790146964931037789627004853326013944, 56644684790146964931037789627004853326013973⟩,
  ⟨55414970091077541749454402352194995216601254, 55414970091077541749454402352194995216601284⟩,
  ⟨54224869488665725679274149145998661606146546, 54224869488665725679274149145998661606146576⟩,
  ⟨53072699561015341494313593986553540193044084, 53072699561015341494313593986553540193044114⟩,
  ⟨51956865368117174600074246027877680487417653, 51956865368117174600074246027877680487417683⟩,
  ⟨50875854929125920885122043376146343878592269, 50875854929125920885122043376146343878592299⟩,
  ⟨49828234097654712194215454907785512538523533, 49828234097654712194215454907785512538523563⟩,
  ⟨48812641802638869517208381018832909650417186, 48812641802638869517208381018832909650417216⟩,
  ⟨47827785625266517558025373331300798532702368, 47827785625266517558025373331300798532702398⟩,
  ⟨46872437685125461613873906909455876016556722, 46872437685125461613873906909455876016556752⟩,
  ⟨45945430811105282311163875928746587775536206, 45945430811105282311163875928746587775536237⟩,
  ⟨45045654974749187309583861177375531273525486, 45045654974749187309583861177375531273525518⟩,
  ⟨44172053965696727104526968762099473354528644, 44172053965696727104526968762099473354528676⟩,
  ⟨43323622290618114184273381773413703503642323, 43323622290618114184273381773413703503642355⟩,
  ⟨42499402278633140446014884056982687303744732, 42499402278633140446014884056982687303744764⟩,
  ⟨41698481377649914820808089633716549059184043, 41698481377649914820808089633716549059184076⟩,
  ⟨40919989627366246202988823809352285325866971, 40919989627366246202988823809352285325867005⟩,
  ⟨40163097295863171166134474459296119612090226, 40163097295863171166134474459296119612090260⟩,
  ⟨39427012667798060804335841018538972329868983, 39427012667798060804335841018538972329869017⟩,
  ⟨38710979973184797439853428226063003920792338, 38710979973184797439853428226063003920792372⟩,
  ⟨38014277446640378173890464192264695557844416, 38014277446640378173890464192264695557844451⟩,
  ⟨37336215507789629793898491023455598369946089, 37336215507789629793898491023455598369946124⟩,
  ⟨36676135054260242178033700618390949971141139, 36676135054260242178033700618390949971141175⟩,
  ⟨36033405859375965693660846409836241311306865, 36033405859375965693660846409836241311306901⟩,
  ⟨35407425067272771476518874039901824533377792, 35407425067272771476518874039901824533377829⟩,
  ⟨34797615778726600618443146055593920171567930, 34797615778726600618443146055593920171567968⟩,
  ⟨34203425721497018412922648037734806481635652, 34203425721497018412922648037734806481635691⟩,
  ⟨33624325999463125319048921471110113520960414, 33624325999463125319048921471110113520960453⟩,
  ⟨33059809915260488102557981203568865175812542, 33059809915260488102557981203568865175812581⟩,
  ⟨32509391861524270942447115655169110435227847, 32509391861524270942447115655169110435227887⟩,
  ⟨31972606276207435959082673783383518546326615, 31972606276207435959082673783383518546326656⟩,
  ⟨31449006657776793251921839452863740358508266, 31449006657776793251921839452863740358508307⟩,
  ⟨30938164636396472489882925127484856131373360, 30938164636396472489882925127484856131373401⟩,
  ⟨30439669097490464548997222999889825748847461, 30439669097490464548997222999889825748847502⟩,
  ⟨29953125354335415349512444806456102888894108, 29953125354335415349512444806456102888894150⟩,
  ⟨29478154366573810906113033181668013257370215, 29478154366573810906113033181668013257370258⟩,
  ⟨29014392001757853094863567108459356693344283, 29014392001757853094863567108459356693344327⟩,
  ⟨28561488337237303437947866434629905305491421, 28561488337237303437947866434629905305491466⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma smallBase_eq : coefficientRow 128 0 (exactNat (2^160) 1) = smallBase := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem smallBase_sound {m : ℕ} (hm : m ≤ 128) :
    List.Forall₂ (Contains (2^160)) (smallBase.take m) ((List.range m).map normalizedQ) := by
  rw [← smallBase_eq,take_coefficientRow hm]
  have h := coefficientRow_sound m (normalizedCoeffInterval_sound (2^160) 0)
  apply List.forall₂_of_length_eq_of_get
  · simp [length_coefficientRow]
  · intro i hi hj
    simpa [normalizedCoeffInterval] using h i hi

end OMA.A115257Cubic.Dyadic

/- Direct binomial evaluation of rounded moments. -/

namespace OMA.A115257Cubic.Dyadic

open scoped fwdDiff

private lemma differences_iterate (j : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    differences j f m = (-1:ℝ)^j * ((fwdDiff (1:ℕ))^[j]) f m := by
  induction j generalizing m with
  | zero => simp [differences]
  | succ j ih =>
    simp only [differences,difference,ih,Function.iterate_succ_apply',fwdDiff,pow_succ]
    ring

private lemma neg_one_pow_shift (j k : ℕ) (hk : k ≤ j) :
    (-1:ℝ)^j * (-1:ℝ)^(j-k) = (-1:ℝ)^k := by
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hk, pow_add]
  rw [mul_assoc, ← mul_pow]
  simp

lemma differences_binomial (j : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    differences j f m =
      ∑ k ∈ Finset.range (j+1), ((-1:ℝ)^k * (j.choose k:ℝ)) * f (m+k) := by
  rw [differences_iterate, fwdDiff_iter_eq_sum_shift,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [nsmul_eq_mul,mul_one,zsmul_eq_mul]
  push_cast
  calc
    (-1:ℝ)^j * (((-1:ℝ)^(j-k) * (j.choose k:ℝ)) * f (m+k)) =
        (((-1:ℝ)^j * (-1:ℝ)^(j-k)) * (j.choose k:ℝ)) * f (m+k) := by ring
    _ = _ := by rw [neg_one_pow_shift j k hk']

private def fastChoose (n k : ℕ) : ℕ := n.factorial/(k.factorial*(n-k).factorial)

private lemma fastChoose_eq {n k : ℕ} (h : k ≤ n) : fastChoose n k = n.choose k := by
  have he := Nat.choose_mul_factorial_mul_factorial h
  rw [mul_assoc] at he
  unfold fastChoose
  rw [← he,Nat.mul_div_cancel _ (by positivity)]

private def sumIntervals : ℕ → (ℕ → Interval) → Interval
  | 0, _ => ⟨0,0⟩
  | n+1, f => add (sumIntervals n f) (f n)

private lemma contains_sumIntervals (S : ℤ) (n : ℕ) (I : ℕ → Interval) (f : ℕ → ℝ)
    (h : ∀ i < n, Contains S (I i) (f i)) :
    Contains S (sumIntervals n I) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp [sumIntervals,Contains]
  | succ n ih =>
    rw [sumIntervals,Finset.sum_range_succ]
    exact contains_add (ih fun i hi => h i (by omega)) (h n (by omega))

private def signedMultiple (j k : ℕ) (I : Interval) : Interval :=
  let v := (fastChoose j k:ℤ)
  if k % 2 = 0 then ⟨v*I.lo,v*I.hi⟩ else ⟨-v*I.hi,-v*I.lo⟩

private lemma signedMultiple_sound {S : ℤ} {j k : ℕ} (hkj : k ≤ j)
    {I : Interval} {x : ℝ} (h : Contains S I x) :
    Contains S (signedMultiple j k I) (((-1:ℝ)^k*(j.choose k:ℝ))*x) := by
  unfold signedMultiple
  rw [fastChoose_eq hkj]
  have hv : 0 ≤ (j.choose k:ℝ) := by positivity
  have hLo := mul_le_mul_of_nonneg_left h.1 hv
  have hHi := mul_le_mul_of_nonneg_left h.2 hv
  by_cases he : k%2=0
  · obtain ⟨t,rfl⟩ : Even k := ⟨k/2,by omega⟩
    simp only [if_pos he, Even.add_self, Even.neg_one_pow,one_mul,Contains,Int.cast_mul,Int.cast_natCast]
    constructor <;> linarith only [hLo,hHi]
  · obtain ⟨t,rfl⟩ : Odd k := ⟨k/2,by omega⟩
    have ho : Odd (2*t+1) := ⟨t,rfl⟩
    simp only [if_neg he,ho.neg_one_pow,neg_mul,one_mul,Contains,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
    constructor <;> linarith only [hLo,hHi]

private def binomialMoment (j : ℕ) (xs : List Interval) : Interval :=
  sumIntervals (j+1) (fun k => signedMultiple j k (xs[k]?.getD ⟨0,0⟩))

lemma binomialMoment_sound {S : ℤ} {j : ℕ} {xs : List Interval} {f : ℕ → ℝ}
    (h : RowContains S xs f) (hj : j < xs.length) :
    Contains S (binomialMoment j xs) (differences j f 0) := by
  rw [differences_binomial]
  apply contains_sumIntervals
  intro k hk
  have hkl : k < xs.length := by omega
  rw [List.getElem?_eq_getElem hkl]
  exact signedMultiple_sound (by omega) (by simpa using h k hkl)

end OMA.A115257Cubic.Dyadic

/- Kernel-checked initial moments in compact form. -/

namespace OMA.A115257Cubic.Dyadic

private def base100 : List Interval := [
  ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
  ⟨1278813932664540053428224228626747642198940975104, 1278813932664540053428224228626747642198940975104⟩,
  ⟨1164634117248063262943561351070788031288321245184, 1164634117248063262943561351070788031288321245184⟩,
  ⟨1083280998763823549723239050812166808514504687616, 1083280998763823549723239050812166808514504687616⟩,
  ⟨1020928115188731927419505182521841989743783444480, 1020928115188731927419505182521841989743783444480⟩,
  ⟨970851791845431413155186727140610093982104420352, 970851791845431413155186727140610093982104420352⟩,
  ⟨929304109743993954078559338016274155973868781568, 929304109743993954078559338016274155973868781568⟩,
  ⟨893994669106558743904666656271163835699951566848, 893994669106558743904666656271163835699951566848⟩,
  ⟨863427622676378029241970033468469823279613345792, 863427622676378029241970033468469823279613345792⟩,
  ⟨836575575469243518541696151800013308278677176320, 836575575469243518541696151800013308278677176320⟩,
  ⟨812704410537339729062968211908094311213641498624, 812704410537339729062968211908094311213641498624⟩,
  ⟨791272560195341609555954458566517695645782900736, 791272560195341609555954458566517695645782900736⟩,
  ⟨771869852597953230214192894106711652832521486336, 771869852597953230214192894106711652832521486336⟩,
  ⟨754178699585084683594037112352555495733197799424, 754178699585084683594037112352555495733197799424⟩,
  ⟨737948535188711604280861581127105212561720606720, 737948535188711604280861581127105212561720606720⟩,
  ⟨722978444951063585294040427157828813523592937472, 722978444951063585294040427157828813523592937472⟩,
  ⟨709105039553000017451538268851153104065756397568, 709105039553000017451538268851153104065756397568⟩,
  ⟨696193789460968839485775289679164276456122482688, 696193789460968839485775289679164276456122482688⟩,
  ⟨684132704737206317066491911173174883714420703232, 684132704737206317066491911173174883714420703232⟩,
  ⟨672827641180071884838435231102538920454971719680, 672827641180071884838435231102538920454971719680⟩,
  ⟨662198757699104974795884880543926299577104203776, 662198757699104974795884880543926299577104203776⟩,
  ⟨652177803691678830939672502936235212253297639424, 652177803691678830939672502936235212253297639424⟩,
  ⟨642706014754220731790848319970845209987167289344, 642706014754220731790848319970845209987167289344⟩,
  ⟨633732460938926613399086094136642216419850715136, 633732460938926613399086094136642216419850715136⟩,
  ⟨625212736236798138389748560496618528081077862400, 625212736236798138389748560496618528081077862400⟩,
  ⟨617107908536280777558671703074867193257564045312, 617107908536280777558671703074867193257564045312⟩,
  ⟨609383670669513890472361695596367072981782888448, 609383670669513890472361695596367072981782888448⟩,
  ⟨602009648314834349192986410313554670598391595008, 602009648314834349192986410313554670598391595008⟩,
  ⟨594958831427868287869703205539682053764040097792, 594958831427868287869703205539682053764040097792⟩,
  ⟨588207103818588507563411954875579197002046504960, 588207103818588507563411954875579197002046504960⟩,
  ⟨581732851349741135527536426847097067773890658304, 581732851349741135527536426847097067773890658304⟩,
  ⟨575516633598868664481925413567661428208237019136, 575516633598868664481925413567661428208237019136⟩,
  ⟨569540907114716004971161581629600756043293392896, 569540907114716004971161581629600756043293392896⟩,
  ⟨563789790898990615091830568330135987776634486784, 563789790898990615091830568330135987776634486784⟩,
  ⟨558248866662210249462937833402335984421898813440, 558248866662210249462937833402335984421898813440⟩,
  ⟨552905007885675179890915540527389486018532999168, 552905007885675179890915540527389486018532999168⟩,
  ⟨547746232877863163032266277834022792805510807552, 547746232877863163032266277834022792805510807552⟩,
  ⟨542761577921515316484272761136282436434282545152, 542761577921515316484272761136282436434282545152⟩,
  ⟨537940987325627697674826099417451794283772755968, 537940987325627697674826099417451794283772755968⟩,
  ⟨533275217767975865623532087114784246453242979840, 533275217767975865623532087114784246453242979840⟩,
  ⟨528755754771403394912297610155064691162243125264, 528755754771403394912297610155064691162243125264⟩,
  ⟨524374739525717156343684011655367341075117502566, 524374739525717156343684011655367341075117502566⟩,
  ⟨520124904565610217194050269894906278680156759674, 520124904565610217194050269894906278680156759675⟩,
  ⟨515999517058160674562688192629120652224041991750, 515999517058160674562688192629120652224041991795⟩,
  ⟨511992328652423768084315605641734952517968682284, 511992328652423768084315605641734952517968683321⟩,
  ⟨508097531007243970611272706542008324906299761821, 508097531007243970611272706542008324906299778130⟩,
  ⟨504309716248560348149731717035500637007418410611, 504309716248560348149731717035500637007418607450⟩,
  ⟨500623841719599296798273803807518147469902602300, 500623841719599296798273803807518147469904546179⟩,
  ⟨497035198480753194896450410655613225729459441107, 497035198480753194896450410655613225729475796086⟩,
  ⟨493539383094064941846730927677676785223298933231, 493539383094064941846730927677676785223419469130⟩,
  ⟨490132272292825829608584097862828276032202753306, 490132272292825829608584097862828276032996825980⟩,
  ⟨486810000192059259976353116696791546955441117612, 486810000192059259976353116696791546960189720345⟩,
  ⟨483568937742392729686196857505389658919589899407, 483568937742392729686196857505389658945680297764⟩,
  ⟨480405674169465910796576941521504281217035650264, 480405674169465910796576941521504281350028848506⟩,
  ⟨477317000174765937012135411628824036190549051470, 477317000174765937012135411628824036824539637106⟩,
  ⟨474299892702589763757575548760587822967935834806, 474299892702589763757575548760587825813318081452⟩,
  ⟨471351501102502589238470357181215111111672826279, 471351501102502589238470357181215123202609494677⟩,
  ⟨468469134537846241170626016857363613728921964216, 468469134537846241170626016857363662610814664670⟩,
  ⟨465650250509094532148829977811522706635786749434, 465650250509094532148829977811522895448363242779⟩,
  ⟨462892444376604243474925104051827459726140251376, 462892444376604243474925104051828159093972613615⟩,
  ⟨460193439780945835560583031815396682666404076117, 460193439780945835560583031815399174850700414915⟩,
  ⟨457551079870830814559688761550114003238445381161, 457551079870830814559688761550122571735500484720⟩,
  ⟨454963319258945838336180811643888933382710261334, 454963319258945838336180811643917430210608850919⟩,
  ⟨452428216634978215918371759675456948535080006144, 452428216634978215918371759675548836842211205124⟩,
  ⟨449943927972959899057173276387734984610130858817, 449943927972959899057173276388022859418127216976⟩,
  ⟨447508700276925064997184935176337719507450327633, 447508700276925064997184935177215631902425677267⟩,
  ⟨445120865814903656271811963662704011548309490431, 445120865814903656271811963665314698745659059795⟩,
  ⟨442778836796573455372411780819911080122553953596, 442778836796573455372411780827493423197328570665⟩,
  ⟨440481100454563323517869935977947430692527420969, 440481100454563323517869935999486662213674960283⟩,
  ⟨438226214493522913685077015989841570876649303309, 438226214493522913685077016049768133744054179500⟩,
  ⟨436012802874720386477670361470516670515619490327, 436012802874720386477670361634014362495582796031⟩,
  ⟨433839551907160284694135445391868915924461988845, 433839551907160284694135445829803158474082248725⟩,
  ⟨431705206619081131271646094930134837233055567354, 431705206619081131271646096082999781495099841106⟩,
  ⟨429608567386241664283230333989182294800414773356, 429608567386241664283230336974951742165567445822⟩,
  ⟨427548486795674932555754161732631199932287228391, 427548486795674932555754169347288444755782021742⟩,
  ⟨425523866725614532587222282011505025128323552611, 425523866725614532587222301151561566476338287952⟩,
  ⟨423533655624106384355202704160466627841555480764, 423533655624106384355202751616809728861669794871⟩,
  ⟨421576845970438100963616375036029629827665336035, 421576845970438100963616491192104631536776657293⟩,
  ⟨419652471904968396391219637668830903103113963238, 419652471904968396391219918538868091872856124911⟩,
  ⟨417759607014240459417452672180830551427196271783, 417759607014240459417453343588594301924604152936⟩,
  ⟨415897362259432724573461420913177137149103457651, 415897362259432724573463008619820995053817571665⟩,
  ⟨414064884037252811901041856001920189000829373650, 414064884037252811901045572447117709495495200176⟩,
  ⟨412261352363328584282294344012651247279481287753, 412261352363328584282302960209692642271212163635⟩,
  ⟨410485979169005703427548453644047098571879720559, 410485979169005703427568249669555087338757164263⟩,
  ⟨408738006703233801922618982421732092678460028183, 408738006703233801922664079358791873159157005723⟩,
  ⟨407016706031922285479965880668964248589166885100, 407016706031922285480067796993656556585783507291⟩,
  ⟨405321375627779654396374582935729566502019039096, 405321375627779654396603184200345808647229515722⟩,
  ⟨403651340044223997306297646481744116308422822429, 403651340044223997306806804069944202514141899438⟩,
  ⟨402005948667473082254931446331536840386004166756, 402005948667473082256058009637011801073437107074⟩,
  ⟨400384574541395674644961483350289602362379359746, 400384574541395674647438738610430407646831920208⟩,
  ⟨398786613260136165013562475656550119273730777149, 398786613260136165018978379335993059095467374782⟩,
  ⟨397211481923916573764513192737083993270718203801, 397211481923916573776289818687333172739165334426⟩,
  ⟨395658618153777326790159528152395244653439857556, 395658618153777326815638220010775477674386618718⟩,
  ⟨394127479161344263244708687328680196298049168547, 394127479161344263299572772923620958484488863597⟩,
  ⟨392617540870007177272426635461370332281859244734, 392617540870007177390050258970041172724132483671⟩,
  ⟨391128297084167519393401006402125351971978909790, 391128297084167519644548748709048052027115589357⟩,
  ⟨389659258703462115350396059909859696515653834388, 389659258703462115884613084144098643125900155569⟩,
  ⟨388209952979098072692258834526369088845196027734, 388209952979098073824601718687296540344758700884⟩,
  ⟨386779922809643386307137448896442713163463872218, 386779922809643388699466369780583709475885558762⟩,
  ⟨385368726073809872653547023454820190576847665075, 385368726073809877692618433531768488947438647268⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma checked_base_lookup (i : Fin 100) :
    binomialMoment i.val smallBase = (base100[i.val]?).getD ⟨0,0⟩ := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem base100_sound : List.Forall₂ (Contains (2^160)) base100
    ((List.range 100).map (fun j => differences j normalizedQ 0)) := by
  apply List.forall₂_of_length_eq_of_get
  · decide
  · intro i hi hj
    have hik : i < 100 := by
      change i < 100 at hi
      exact hi
    have hsmall : RowContains (2^160) smallBase normalizedQ := by
      intro k hk
      have hfull := smallBase_sound (m:=128) le_rfl
      have hk1 : k < (smallBase.take 128).length := by
        have he : smallBase.length=128 := by decide
        simpa [he] using hk
      have hk2 : k < ((List.range 128).map normalizedQ).length := by
        have he : smallBase.length=128 := by decide
        simpa [he] using hk
      simpa using hfull.get hk1 hk2
    have hI := binomialMoment_sound hsmall (j:=i) (by change i < 128; omega)
    have hcheck := checked_base_lookup ⟨i,hik⟩
    change binomialMoment i smallBase = (base100[i]?).getD ⟨0,0⟩ at hcheck
    simpa [hcheck,List.getElem?_eq_getElem hi] using hI

end OMA.A115257Cubic.Dyadic

/- Test accelerated kernel replay of isolated endpoint signs. -/

namespace OMA.A115257Cubic.Dyadic


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def anchor32 : Interval := ⟨437111998408801728370069822310659360315932672, 437111998408801728370069822310659360315932672⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma anchor32_sound : Contains 1461501637330902918203684832716283019655932542976 anchor32 (normalizedQ 32) :=
  advanceCoeff_check (steps := 32) (startCoeff_sound 1461501637330902918203684832716283019655932542976) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def anchor64 : Interval := ⟨111393450649763056963918917869582563899699805, 111393450649763056963918917869582563899699824⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma anchor64_sound : Contains 1461501637330902918203684832716283019655932542976 anchor64 (normalizedQ 64) :=
  advanceCoeff_check (steps := 32) anchor32_sound (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def anchor96 : Interval := ⟨49828234097654712194215454907785512538523533, 49828234097654712194215454907785512538523563⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma anchor96_sound : Contains 1461501637330902918203684832716283019655932542976 anchor96 (normalizedQ 96) :=
  advanceCoeff_check (steps := 32) anchor64_sound (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def anchor128 : Interval := ⟨28119106999891831032772529295539752793265195, 28119106999891831032772529295539752793265241⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma anchor128_sound : Contains 1461501637330902918203684832716283019655932542976 anchor128 (normalizedQ 128) :=
  advanceCoeff_check (steps := 32) anchor96_sound (by decide +kernel)

end OMA.A115257Cubic.Dyadic

/- A cubic divisor gives a bounded integer cubic with a root in the verified bracket. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1
open OMA.A115257Cubic.ParentLemmas

private lemma reciprocal_root_maps {n : ℕ} {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (y : ℂ) (hy : (A.map (Int.castRingHom ℂ)).eval y = 0) :
    y ≠ 0 ∧ ((polyQ n).map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
  have hAmapC : A.map (Int.castRingHom ℂ) =
      (C (g.coeff 0)⁻¹ * g.reverse).map (algebraMap ℚ ℂ) := by
    rw [← hAmap, Polynomial.map_map]
    rfl
  have hg0 : g.coeff 0 ≠ 0 := by
    have hp0 : (polyQ n).coeff 0 = 1 := by
      have hq := coeff_family true n 0
      simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_add, div_one] at hq
      rw [hq]; norm_num [Nat.centralBinom]
    obtain ⟨h, hh⟩ := hdiv
    have : g.coeff 0 * h.coeff 0 = 1 := by rw [← Polynomial.mul_coeff_zero, ← hh, hp0]
    exact left_ne_zero_of_mul (by rw [this]; norm_num)
  have hgrev_eval : (g.reverse.map (algebraMap ℚ ℂ)).eval y = 0 := by
    rw [hAmapC, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hy
    have hinv_ne : (algebraMap ℚ ℂ) (g.coeff 0)⁻¹ ≠ 0 :=
      (_root_.map_ne_zero _).mpr (inv_ne_zero hg0)
    exact (mul_eq_zero.mp hy).resolve_left hinv_ne
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_reverse] at hgrev_eval
    have hglc : g.leadingCoeff ≠ 0 := by
      intro hl
      have hgzero : g = 0 := Polynomial.leadingCoeff_eq_zero.mp hl
      rw [hgzero, Polynomial.reverse_zero, mul_zero] at hAmap
      have := congrArg Polynomial.leadingCoeff hAmap
      rw [(hAm.map _).leadingCoeff, Polynomial.leadingCoeff_zero] at this
      norm_num at this
    exact (_root_.map_ne_zero (algebraMap ℚ ℂ)).mpr hglc hgrev_eval
  have hg_eval_inv : (g.map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
    have hdeg_map : (g.map (algebraMap ℚ ℂ)).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective g
    have hdeg_rev : (g.reverse.map (algebraMap ℚ ℂ)).natDegree ≤ g.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
      exact Polynomial.reverse_natDegree_le g
    have hrel : (g.reverse.map (algebraMap ℚ ℂ)).eval y =
        y ^ g.natDegree * (g.map (algebraMap ℚ ℂ)).eval y⁻¹ := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg_rev (Nat.lt_succ_self _)),
        Polynomial.eval_eq_sum_range, hdeg_map, Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range (g.natDegree + 1),
          y ^ g.natDegree * ((g.map (algebraMap ℚ ℂ)).coeff k * y⁻¹ ^ k) =
          (algebraMap ℚ ℂ (g.coeff k)) * y ^ (g.natDegree - k) := by
        intro k hk
        have hkle : k ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.coeff_map, mul_left_comm, inv_pow, ← div_eq_mul_inv,
          pow_sub₀ y hy_ne hkle]
        ring
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_range_reflect (fun k => algebraMap ℚ ℂ (g.coeff k) * y ^ (g.natDegree - k))
        (g.natDegree + 1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub1 : g.natDegree + 1 - 1 - i = g.natDegree - i := by omega
      have hsub2 : g.natDegree - (g.natDegree - i) = i := by omega
      rw [hsub1, hsub2, Polynomial.coeff_map, Polynomial.coeff_reverse, revAt_le hile]
    rw [hrel] at hgrev_eval
    exact (mul_eq_zero.mp hgrev_eval).resolve_left (pow_ne_zero _ hy_ne)
  have hQ_eval : ((polyQ n).map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
    obtain ⟨h, hh⟩ := hdiv
    rw [hh, Polynomial.map_mul, Polynomial.eval_mul, hg_eval_inv, zero_mul]
  exact ⟨hy_ne,hQ_eval⟩

private lemma reciprocal_root_norm_lt {n : ℕ} {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (y : ℂ) (hy : (A.map (Int.castRingHom ℂ)).eval y = 0) : ‖y‖ < 16 := by
  obtain ⟨hne, hr⟩ := reciprocal_root_maps hdiv hAm hAmap y hy
  have h := polyQ_root_norm_gt n hr
  rw [norm_inv, one_div, inv_lt_inv₀ (by norm_num) (norm_pos_iff.mpr hne)] at h
  exact h

private lemma cubic_coeff_bounds {A : ℤ[X]} (hm : A.Monic) (hd : A.natDegree = 3)
    (hr : ∀ z, (A.map (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ < 16) :
    |(A.coeff 2 : ℝ)| < 48 ∧ |(A.coeff 1 : ℝ)| < 768 ∧ |(A.coeff 0 : ℝ)| < 4096 := by
  let B := A.map (Int.castRingHom ℂ)
  have hb : B.Monic := hm.map _
  have hbd : B.natDegree = 3 := (hm.natDegree_map _).trans hd
  have hsplit : B.Splits := IsAlgClosed.splits B
  have hcard : B.roots.card = 3 := hsplit.natDegree_eq_card_roots.symm.trans hbd
  obtain ⟨x,y,z,hxyz⟩ := Multiset.card_eq_three.mp hcard
  have hx : ‖x‖ < 16 := hr _ ((mem_roots hb.ne_zero).mp (by rw [hxyz]; simp))
  have hy : ‖y‖ < 16 := hr _ ((mem_roots hb.ne_zero).mp (by rw [hxyz]; simp))
  have hz : ‖z‖ < 16 := hr _ ((mem_roots hb.ne_zero).mp (by rw [hxyz]; simp))
  have he : B = (X-C x)*(X-C y)*(X-C z) := by
    rw [hsplit.eq_prod_roots_of_monic hb,hxyz]
    simp [mul_assoc]
  have hform : B = X^3+C (-(x+y+z))*X^2+C (x*y+x*z+y*z)*X+C (-(x*y*z)) := by
    rw [he]
    simp only [map_neg, map_add, map_mul]
    ring
  have ha : B.coeff 2 = -(x+y+z) := by
    rw [hform, show C (x*y+x*z+y*z)*X = C (x*y+x*z+y*z)*X^1 by simp]
    simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
    norm_num
  have hb' : B.coeff 1 = x*y+x*z+y*z := by
    rw [hform, show C (x*y+x*z+y*z)*X = C (x*y+x*z+y*z)*X^1 by simp]
    simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
    norm_num
  have hc : B.coeff 0 = -(x*y*z) := by
    rw [hform, show C (x*y+x*z+y*z)*X = C (x*y+x*z+y*z)*X^1 by simp]
    simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
    norm_num
  have hn (k : ℕ) : ‖B.coeff k‖ = |(A.coeff k : ℝ)| := by
    dsimp [B]
    rw [coeff_map,Int.coe_castRingHom,Complex.norm_intCast]
  have mul_bound (u v : ℂ) (hu : ‖u‖ < 16) (hv : ‖v‖ < 16) : ‖u*v‖ < 256 := by
    rw [norm_mul]
    calc
      ‖u‖*‖v‖ ≤ ‖u‖*16 := mul_le_mul_of_nonneg_left hv.le (norm_nonneg _)
      _ < 256 := by nlinarith
  have hxy := mul_bound x y hx hy
  have hxz := mul_bound x z hx hz
  have hyz := mul_bound y z hy hz
  have hsum (u v w : ℂ) : ‖u+v+w‖ ≤ ‖u‖+‖v‖+‖w‖ :=
    by linarith [norm_add_le (u+v) w,norm_add_le u v]
  rw [← hn 2,← hn 1,← hn 0,ha,hb',hc,norm_neg,norm_neg]
  refine ⟨by linarith [hsum x y z],by linarith [hsum (x*y) (x*z) (y*z)],?_⟩
  rw [norm_mul]
  calc
    ‖x*y‖*‖z‖ ≤ ‖x*y‖*16 := mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)
    _ < 4096 := by nlinarith

private lemma polynomial_cubic_eval {A : ℤ[X]} (hm : A.Monic) (hd : A.natDegree = 3) (x : ℝ) :
    (A.map (Int.castRingHom ℝ)).eval x =
      x^3+(A.coeff 2 : ℝ)*x^2+(A.coeff 1 : ℝ)*x+(A.coeff 0 : ℝ) := by
  have hdeg : (A.map (Int.castRingHom ℝ)).natDegree = 3 := (hm.natDegree_map _).trans hd
  have htop : A.coeff 3 = 1 := by rw [← hd, ← leadingCoeff,hm.leadingCoeff]
  rw [eval_eq_sum_range,hdeg]
  simp [Finset.sum_range_succ,coeff_map,htop]
  ring

private lemma polyQ_real_eval (n : ℕ) (x : ℝ) :
    ((polyQ n).map (algebraMap ℚ ℝ)).eval x =
      ∑ k ∈ Finset.range (n+1), (((Nat.centralBinom k)^2/(k+1):ℕ):ℝ)*x^k := by
  unfold polyQ
  rw [Polynomial.map_sum,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,cQ_cast_real]
  push_cast
  rfl

private lemma altSum_eq_scaled_Q (n : ℕ) (t : ℝ) :
    altSum t (n+1) normalizedQ = ((polyQ n).map (algebraMap ℚ ℝ)).eval (-t/16) := by
  rw [polyQ_real_eval]
  apply Finset.sum_congr rfl
  intro k hk
  unfold normalizedQ
  rw [div_pow]
  ring

private lemma polyQ_eval_pos_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < ((polyQ n).map (algebraMap ℚ ℝ)).eval x := by
  rw [polyQ_real_eval]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)) ?_
  exact ⟨0,Finset.mem_range.mpr (by omega),by norm_num [Nat.centralBinom]⟩

private lemma real_cubic_root {A : ℤ[X]} (hm : A.Monic) (hd : A.natDegree = 3)
    (h : |(A.coeff 2 : ℝ)| < 48 ∧ |(A.coeff 1 : ℝ)| < 768 ∧ |(A.coeff 0 : ℝ)| < 4096) :
    ∃ y : ℝ, (A.map (Int.castRingHom ℝ)).eval y = 0 := by
  let f := fun y : ℝ => (A.map (Int.castRingHom ℝ)).eval y
  have hn : f (-100) < 0 := by
    dsimp [f]
    rw [polynomial_cubic_eval hm hd]
    rcases h with ⟨ha,hb,hc⟩
    have ha' := (abs_lt.mp ha).2
    have hb' := (abs_lt.mp hb).1
    have hc' := (abs_lt.mp hc).2
    norm_num
    linarith
  have hp : 0 < f 100 := by
    dsimp [f]
    rw [polynomial_cubic_eval hm hd]
    rcases h with ⟨ha,hb,hc⟩
    have ha' := (abs_lt.mp ha).1
    have hb' := (abs_lt.mp hb).1
    have hc' := (abs_lt.mp hc).1
    norm_num
    linarith
  have hc : Continuous f := by
    have he : f = (fun x : ℝ => x^3+(A.coeff 2 : ℝ)*x^2+(A.coeff 1 : ℝ)*x+(A.coeff 0 : ℝ)) :=
      funext (polynomial_cubic_eval hm hd)
    rw [he]
    fun_prop
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by norm_num : (-100:ℝ)≤100)
    hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (-100)) (f 100) from ⟨hn.le,hp.le⟩)
  exact ⟨y,hy⟩

private lemma int_cast_reverse_root {A : ℤ[X]} {y : ℝ}
    (hy : (A.map (Int.castRingHom ℝ)).eval y = 0) :
    (A.map (Int.castRingHom ℂ)).eval (y : ℂ) = 0 := by
  have hmap : A.map (Int.castRingHom ℂ) = (A.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by
    rw [map_map]
    rfl
  rw [hmap,eval_map,show (y:ℂ)=algebraMap ℝ ℂ y by rfl,eval₂_hom,hy,map_zero]

private lemma ofReal_polyQ_eval {n : ℕ} {x : ℝ}
    (h : ((polyQ n).map (algebraMap ℚ ℂ)).eval (x : ℂ) = 0) :
    ((polyQ n).map (algebraMap ℚ ℝ)).eval x = 0 := by
  have he : (polyQ n).map (algebraMap ℚ ℂ) =
      ((polyQ n).map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by
    rw [map_map,IsScalarTower.algebraMap_eq ℚ ℝ ℂ]
  rw [he,eval_map,show (x:ℂ)=algebraMap ℝ ℂ x by rfl,eval₂_hom] at h
  exact (_root_.map_eq_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective).mp h

private lemma constant_congruence (z : ℤ) (h : z.natAbs.factorization 2 = 2) : z % 8 = 4 := by
  have hne : z.natAbs ≠ 0 := by intro h0; simp [h0] at h
  have h4 : (4:ℕ) ∣ z.natAbs := (Nat.prime_two.pow_dvd_iff_le_factorization hne (k:=2)).mpr (by omega)
  have h8 : ¬ (8:ℕ) ∣ z.natAbs := by
    intro h8
    have hh := (Nat.prime_two.pow_dvd_iff_le_factorization hne (k:=3)).mp h8
    omega
  have hi4 : (4:ℤ) ∣ z := Int.natAbs_dvd_natAbs.mp (by simpa using h4)
  have hi8 : ¬ (8:ℤ) ∣ z := fun hx => h8 (by simpa using Int.natAbs_dvd_natAbs.mpr hx)
  omega

/-- The reciprocal root annulus constrains the middle coefficients. -/
private lemma cubic_middle_coeff_bound {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
    (h1 : 64*D*n < (n+1)^2)
    (h2 : 16*(n:ℝ)*((n:ℝ)+1) ≤ (1+1/(D:ℝ))^(n+1-n/2))
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (hcoeff : |(A.coeff 2:ℝ)| < 48 ∧ |(A.coeff 1:ℝ)| < 768 ∧ |(A.coeff 0:ℝ)| < 4096)
    {u : ℝ} (hu : 0 < u) (huA : (A.map (Int.castRingHom ℝ)).eval (-u) = 0) :
    |(A.coeff 1:ℝ)-16*(A.coeff 2:ℝ)| < 48*(16/((D:ℝ)+1)) := by
  classical
  let e : ℝ := 16/((D:ℝ)+1)
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have he16 : 0 < 16-e := by
    dsimp [e]
    have h : (16:ℝ)/(D+1) < 16 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hnorm (y : ℂ) (hy : (A.map (Int.castRingHom ℂ)).eval y = 0) :
      16-e < ‖y‖ ∧ ‖y‖ < 16 := by
    refine ⟨?_,reciprocal_root_norm_lt hdiv hAm hAmap y hy⟩
    obtain ⟨hyne, hroot⟩ := reciprocal_root_maps hdiv hAm hAmap y hy
    have hz := abel_root_norm_lt hD hn h1 h2 hroot
    rw [norm_mul, Complex.norm_ofNat, norm_inv, ← div_eq_mul_inv] at hz
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hyne
    have hz' := (div_lt_iff₀ hyn).mp hz
    have heq : (16-e)*(1+1/(D:ℝ)) = 16 := by
      dsimp [e]
      field_simp
      ring
    have hh : 0 < 1+1/(D:ℝ) := by positivity
    apply (mul_lt_mul_iff_of_pos_right hh).mp
    rw [heq,mul_comm ‖y‖]
    exact hz'
  let B := A.map (Int.castRingHom ℂ)
  have hm : B.Monic := hAm.map _
  have hd : B.natDegree = 3 := (hAm.natDegree_map _).trans hAd
  have hsplit : B.Splits := IsAlgClosed.splits B
  have hcard : B.roots.card = 3 := hsplit.natDegree_eq_card_roots.symm.trans hd
  have huB : B.eval (-(u:ℂ)) = 0 := by
    simpa using int_cast_reverse_root huA
  have humem : -(u:ℂ) ∈ B.roots := (mem_roots hm.ne_zero).mpr huB
  have htwo : (B.roots.erase (-(u:ℂ))).card = 2 := by
    rw [Multiset.card_erase_of_mem humem,hcard]
    rfl
  obtain ⟨y,z,hyz⟩ := Multiset.card_eq_two.mp htwo
  have hxyz : B.roots = {-(u:ℂ),y,z} := by
    rw [← Multiset.cons_erase humem,hyz]
    rfl
  have hyB : B.eval y = 0 := (mem_roots hm.ne_zero).mp (by rw [hxyz]; simp)
  have hzB : B.eval z = 0 := (mem_roots hm.ne_zero).mp (by rw [hxyz]; simp)
  have huBnd := hnorm _ huB
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hu.le] at huBnd
  have hy := hnorm y hyB
  have hz := hnorm z hzB
  have hform : B = (X+C (u:ℂ))*(X-C y)*(X-C z) := by
    rw [hsplit.eq_prod_roots_of_monic hm,hxyz]
    simp [mul_assoc,sub_neg_eq_add]
  have hVieta : B = X^3+C ((u:ℂ)-(y+z))*X^2+
      C (y*z-(u:ℂ)*(y+z))*X+C ((u:ℂ)*(y*z)) := by
    rw [hform]
    simp only [map_add,map_sub,map_mul]
    ring
  have hVieta' : B = X^3+C ((u:ℂ)-(y+z))*X^2+
      C (y*z-(u:ℂ)*(y+z))*X^1+C ((u:ℂ)*(y*z)) := by simpa only [pow_one] using hVieta
  have ha : (A.coeff 2:ℂ) = (u:ℂ)-(y+z) := by
    have ha := congrArg (fun p : ℂ[X] => p.coeff 2) hVieta'
    simpa only [B,coeff_map,Int.coe_castRingHom,coeff_add,coeff_X_pow,
      coeff_C_mul_X_pow,coeff_C, if_pos rfl, if_true, if_neg (by decide : (2:ℕ) ≠ 3),
      if_neg (by decide : (2:ℕ) ≠ 1), if_neg (by decide : (2:ℕ) ≠ 0),
      zero_add,add_zero] using ha
  have hb : (A.coeff 1:ℂ) = y*z-(u:ℂ)*(y+z) := by
    have hb := congrArg (fun p : ℂ[X] => p.coeff 1) hVieta'
    simpa only [B,coeff_map,Int.coe_castRingHom,coeff_add,coeff_X_pow,
      coeff_C_mul_X_pow,coeff_C, if_pos rfl, if_true, if_neg (by decide : (1:ℕ) ≠ 3),
      if_neg (by decide : (1:ℕ) ≠ 2), if_neg (by decide : (1:ℕ) ≠ 0),
      zero_add,add_zero] using hb
  have hc : (A.coeff 0:ℂ) = (u:ℂ)*(y*z) := by
    have hc := congrArg (fun p : ℂ[X] => p.coeff 0) hVieta'
    simpa [B,coeff_map,coeff_X_pow,coeff_C_mul_X_pow,coeff_C] using hc
  have hconst : (0:ℝ) < A.coeff 0 := by
    by_contra! hnp
    have hnz : A.coeff 0 ≠ 0 := by
      intro hn
      have hprod : (u:ℂ)*(y*z)=0 := by simpa [hn] using hc.symm
      rcases mul_eq_zero.mp hprod with h | h
      · exact (ne_of_gt hu) (Complex.ofReal_eq_zero.mp h)
      · rcases mul_eq_zero.mp h with h | h
        · norm_num [h] at hy
          linarith
        · norm_num [h] at hz
          linarith
    have hn0 : (A.coeff 0:ℝ) < 0 := lt_of_le_of_ne hnp (by exact_mod_cast hnz)
    let f := fun x : ℝ => (A.map (Int.castRingHom ℝ)).eval x
    have hf0 : f 0 < 0 := by simpa [f, ← coeff_zero_eq_eval_zero, coeff_map] using hn0
    have hf100 : 0 < f 100 := by
      rw [show f 100=(A.map (Int.castRingHom ℝ)).eval 100 by rfl,polynomial_cubic_eval hAm hAd]
      have ha := (abs_lt.mp hcoeff.1).1
      have hb := (abs_lt.mp hcoeff.2.1).1
      have hc := (abs_lt.mp hcoeff.2.2).1
      norm_num
      linarith
    have hcont : Continuous f := (A.map (Int.castRingHom ℝ)).continuous
    obtain ⟨w,hw,hzero⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤100)
      hcont.continuousOn (show (0:ℝ)∈Set.Icc (f 0) (f 100) from ⟨hf0.le,hf100.le⟩)
    obtain ⟨hne,hrec⟩ := reciprocal_root_maps hdiv hAm hAmap (w:ℂ) (int_cast_reverse_root hzero)
    have hwr : 0 ≤ w⁻¹ := inv_nonneg.mpr hw.1
    have hrec' : ((polyQ n).map (algebraMap ℚ ℝ)).eval w⁻¹ = 0 :=
      ofReal_polyQ_eval (by simpa only [Complex.ofReal_inv] using hrec)
    exact (ne_of_gt (polyQ_eval_pos_of_nonneg n hwr)) hrec'
  let v := (A.coeff 0:ℝ)/u
  let s := u-(A.coeff 2:ℝ)
  have hv : y*z = (v:ℂ) := by
    dsimp [v]
    push_cast
    apply (eq_div_iff (by exact_mod_cast hu.ne' : (u:ℂ) ≠ 0)).mpr
    simpa [mul_comm] using hc.symm
  have hs : y+z = (s:ℂ) := by
    dsimp [s]
    push_cast
    linear_combination ha
  have hvpos : 0 < v := div_pos hconst hu
  have hvnorm : v = ‖y‖*‖z‖ := by rw [← norm_mul,hv,Complex.norm_real,Real.norm_of_nonneg hvpos.le]
  have hvlo : (16-e)^2 < v := by
    rw [hvnorm,pow_two]
    exact mul_lt_mul'' hy.1 hz.1 he16.le he16.le
  have hvhi : v < 16^2 := by
    rw [hvnorm,pow_two]
    exact mul_lt_mul'' hy.2 hz.2 (norm_nonneg _) (by norm_num)
  have hsbound : |s| < 32 := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,← hs]
    linarith [norm_add_le y z]
  have hb' : (A.coeff 1:ℝ) = v-u*s := by
    rw [hv,hs] at hb
    exact_mod_cast hb
  have he : (A.coeff 1:ℝ)-16*(A.coeff 2:ℝ) = (v-256)+(16-u)*(16+s) := by
    rw [hb']
    dsimp [s]
    ring
  have hdu : 16-u < e := by linarith [huBnd.1]
  apply abs_lt.mpr
  rw [he]
  constructor
  · have ht := mul_lt_mul_of_pos_left
      (show (-16:ℝ) < 16+s by linarith [(abs_lt.mp hsbound).1]) (sub_pos.mpr huBnd.2)
    nlinarith only [hvlo,ht,hdu,sq_nonneg e]
  · have ht := mul_lt_mul_of_pos_left
      (show 16+s < (48:ℝ) by linarith [(abs_lt.mp hsbound).2]) (sub_pos.mpr huBnd.2)
    nlinarith only [hvhi,ht,hdu]

private lemma cubic_middle_coeffs {n : ℕ} (hn : 26112 ≤ n)
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (hb2 : (2:ℤ) ∣ A.coeff 1)
    (hcoeff : |(A.coeff 2:ℝ)| < 48 ∧ |(A.coeff 1:ℝ)| < 768 ∧ |(A.coeff 0:ℝ)| < 4096)
    {u : ℝ} (hu : 0 < u) (huA : (A.map (Int.castRingHom ℝ)).eval (-u) = 0) :
    A.coeff 1 = 16*A.coeff 2 := by
  have h1 : 64*384*n < (n+1)^2 := by nlinarith
  have h2 := bernoulli_exp_bound 384 34 (by decide) (by decide) (by norm_num) n (by omega)
  have hd := cubic_middle_coeff_bound (by decide : 0 < 384) (by omega) h1 h2 hdiv hAm hAd
    hAmap hcoeff hu huA
  have h := abs_lt.mp (hd.trans (by norm_num : (48:ℝ)*(16/(384+1)) < 2))
  have hl' : (-2:ℤ) < A.coeff 1-16*A.coeff 2 := by exact_mod_cast h.1
  have hh' : A.coeff 1-16*A.coeff 2 < (2:ℤ) := by exact_mod_cast h.2
  omega

/-- A rational cubic divisor gives a bounded integral reciprocal cubic
and an alternating root. -/
theorem cubic_candidate_with_geometry {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    ∃ a b c : ℤ, (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ c % 8 = 4 ∧
      |a| < 48 ∧ |b| < 768 ∧ |c| < 4096 ∧
      (26112 ≤ n → b = 16*a) ∧
      (n % 8 = 3 → (4:ℤ) ∣ b) ∧ (n % 8 = 5 → b % 4 = 2) ∧
      (∀ {D : ℕ}, 0 < D → 64*D*n < (n+1)^2 →
        16*(n:ℝ)*((n:ℝ)+1) ≤ (1+1/(D:ℝ))^(n+1-n/2) →
        |(b:ℝ)-16*(a:ℝ)| < 48*(16/((D:ℝ)+1))) ∧
      ∃ u : ℝ, 0 < u ∧ u < 16 ∧ altSum (16/u) (n+1) normalizedQ = 0 ∧
        (c:ℝ) = u^3-(a:ℝ)*u^2+(b:ℝ)*u := by
  obtain ⟨_,A,ham,had,hmap,hv,h3,h5⟩ := cubic_factor_restrictions_strong hn ho hg hd hdiv
  have h_even := reciprocal_coeffs_even_of_cubic hg hd hdiv hmap
  have hr : ∀ z, (A.map (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ < 16 :=
    fun z hz => reciprocal_root_norm_lt hdiv ham hmap z hz
  have hb := cubic_coeff_bounds ham had hr
  obtain ⟨y,hy⟩ := real_cubic_root ham had hb
  obtain ⟨hyne,hroot⟩ := reciprocal_root_maps hdiv ham hmap _ (int_cast_reverse_root hy)
  have hyne' : y ≠ 0 := fun h0 => hyne (by simp [h0])
  have hyinv : ((polyQ n).map (algebraMap ℚ ℝ)).eval y⁻¹ = 0 := by
    apply ofReal_polyQ_eval
    simpa only [Complex.ofReal_inv] using hroot
  have hyneg : y < 0 := by
    by_contra! hbad
    exact (ne_of_gt (polyQ_eval_pos_of_nonneg n (inv_nonneg.mpr hbad))) hyinv
  let u := -y
  have hu : 0 < u := by dsimp [u]; linarith
  have hu16 : u < 16 := by
    have hh := hr _ (int_cast_reverse_root hy)
    rw [Complex.norm_real,Real.norm_of_nonpos hyneg.le] at hh
    exact hh
  let t := 16/u
  have ht : 0 < t := by dsimp [t]; positivity
  have hscale : -t/16 = y⁻¹ := by
    dsimp [t,u]
    field_simp
  have htroot : altSum t (n+1) normalizedQ = 0 := by
    rw [altSum_eq_scaled_Q,hscale,hyinv]
  have hmiddle (hn : 26112 ≤ n) :=
    cubic_middle_coeffs hn hdiv ham had hmap h_even.1 hb hu (by simpa [u] using hy)
  have hoff {D : ℕ} (hD : 0 < D) (h1 : 64*D*n < (n+1)^2)
      (h2 : 16*(n:ℝ)*((n:ℝ)+1) ≤ (1+1/(D:ℝ))^(n+1-n/2)) :=
    cubic_middle_coeff_bound hD (by omega) h1 h2 hdiv ham had hmap hb hu (by simpa [u] using hy)
  rw [polynomial_cubic_eval ham had] at hy
  refine ⟨A.coeff 2,A.coeff 1,A.coeff 0,h_even.2,h_even.1,constant_congruence _ hv,
    ?_,?_,?_,hmiddle,h3,h5,hoff,u,hu,hu16,htroot,?_⟩
  · exact_mod_cast hb.1
  · exact_mod_cast hb.2.1
  · exact_mod_cast hb.2.2
  · dsimp [u]
    linarith only [hy]


theorem cubic_candidate_with_root {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    ∃ a b c : ℤ, (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ c % 8 = 4 ∧
      |a| < 48 ∧ |b| < 768 ∧ |c| < 4096 ∧
      (26112 ≤ n → b = 16*a) ∧
      ∃ u : ℝ, 0 < u ∧ u < 16 ∧ altSum (16/u) (n+1) normalizedQ = 0 ∧
        (c:ℝ) = u^3-(a:ℝ)*u^2+(b:ℝ)*u := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hbb,hcb,hm,_,_,_,hu⟩ :=
    cubic_candidate_with_geometry hn ho hg hd hdiv
  exact ⟨a,b,c,ha,hb,hc,hab,hbb,hcb,hm,hu⟩

/-- A cubic factor gives a bounded integral candidate whose real root is
forced into a bracket validated by opposite endpoint signs. -/
theorem cubic_candidate_in_bracket_with_middle {n : ℕ} (hn : 11 ≤ n) (ho : Odd n) {l r : ℝ}
    (hl : 0 < l) (hlr : l ≤ r)
    (hpos : 0 < altSum l (n+1) normalizedQ) (hneg : altSum r (n+1) normalizedQ < 0)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    ∃ a b c : ℤ, (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ c % 8 = 4 ∧
      |a| < 48 ∧ |b| < 768 ∧ |c| < 4096 ∧
      (26112 ≤ n → b = 16*a) ∧ ∃ u : ℝ, 16/r ≤ u ∧ u ≤ 16/l ∧ (c:ℝ) = u^3-(a:ℝ)*u^2+(b:ℝ)*u := by
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',hmiddle,u,hu,hu16,htroot,hcval⟩ :=
    cubic_candidate_with_root hn ho hg hd hdiv
  let t : ℝ := 16/u
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨m,hm⟩ := ho
  have hnn : n+1=2*(m+1) := by omega
  rw [hnn] at hpos hneg htroot
  have ⟨htl,htr⟩ := alternating_root_mem_bracket (show 0 < m + 1 by omega) ht hl hlr htroot hpos hneg
  have htrp : 0 < r := ht.trans_le htr
  have htu : t*u = 16 := by dsimp [t]; field_simp
  have hlo : 16/r ≤ u := (div_le_iff₀ htrp).mpr (by nlinarith [mul_le_mul_of_nonneg_right htr hu.le])
  have hhi : u ≤ 16/l := (le_div_iff₀ hl).mpr (by nlinarith [mul_le_mul_of_nonneg_right htl hu.le])
  exact ⟨a,b,c,ha,hb,hc,ha',hb',hc',hmiddle,u,hlo,hhi,hcval⟩

theorem cubic_candidate_in_bracket {n : ℕ} (hn : 11 ≤ n) (ho : Odd n) {l r : ℝ}
    (hl : 0 < l) (hlr : l ≤ r)
    (hpos : 0 < altSum l (n+1) normalizedQ) (hneg : altSum r (n+1) normalizedQ < 0)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    ∃ a b c : ℤ, (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ c % 8 = 4 ∧
      |a| < 48 ∧ |b| < 768 ∧ |c| < 4096 ∧
      ∃ u : ℝ, 16/r ≤ u ∧ u ≤ 16/l ∧ (c:ℝ) = u^3-(a:ℝ)*u^2+(b:ℝ)*u := by
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',_,hu⟩ :=
    cubic_candidate_in_bracket_with_middle hn ho hl hlr hpos hneg hg hd hdiv
  exact ⟨a,b,c,ha,hb,hc,ha',hb',hc',hu⟩

end OMA.A115257Cubic

/- Excluding intervals of odd degree by the monotonicity of the negative root. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257

private structure RootBracket (n : ℕ) where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper
  lower_sign : 0 < altSum lower (n+1) normalizedQ
  upper_sign : altSum upper (n+1) normalizedQ < 0

private noncomputable def RootBracket.uLower {n : ℕ} (b : RootBracket n) : ℝ := 16/b.upper
private noncomputable def RootBracket.uUpper {n : ℕ} (b : RootBracket n) : ℝ := 16/b.lower

private lemma RootBracket.root {n : ℕ} (b : RootBracket n) :
    ∃ t ∈ Set.Icc b.lower b.upper, altSum t (n+1) normalizedQ = 0 := by
  have hc : Continuous (fun t => altSum t (n+1) normalizedQ) := by unfold altSum; fun_prop
  exact intermediate_value_Icc' b.lower_le_upper hc.continuousOn
    ⟨b.upper_sign.le,b.lower_sign.le⟩

private lemma root_anti_le {n m : ℕ} (hn : Odd n) (hm : Odd m) (hnm : n ≤ m)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hns : altSum s (n+1) normalizedQ=0) (hmt : altSum t (m+1) normalizedQ=0) :
    t ≤ s := by
  obtain ⟨j,hj⟩ := hn
  obtain ⟨k,hk⟩ := hm
  rw [show n+1=2*(j+1) by omega] at hns
  rw [show m+1=2*(k+1) by omega] at hmt
  rcases lt_or_eq_of_le hnm with h | h
  · exact (positive_roots_strict_anti (by omega) (by omega) hs ht hns hmt).le
  · have hjk : j+1=k+1 := by omega
    rw [hjk] at hns
    exact (unique_positive_alternating_root (by omega) hs ht hns hmt).ge

/-- A verified bracket at an earlier odd degree gives a lower bound on the reciprocal root. -/
lemma RootBracket.lower_of_later {n m : ℕ} (b : RootBracket n)
    (hn : Odd n) (hm : Odd m) (hnm : n ≤ m) {u : ℝ} (hu : 0 < u)
    (hr : altSum (16/u) (m+1) normalizedQ=0) : b.uLower ≤ u := by
  obtain ⟨s,hs,hsr⟩ := b.root
  have h : 16/u ≤ s := root_anti_le hn hm hnm (b.lower_pos.trans_le hs.1) (by positivity) hsr hr
  have hu' := (div_le_iff₀ hu).mp (h.trans hs.2)
  exact (div_le_iff₀ (b.lower_pos.trans_le b.lower_le_upper)).mpr (by rwa [mul_comm])

/-- A verified bracket at a later odd degree gives an upper bound on the reciprocal root. -/
lemma RootBracket.upper_of_earlier {n m : ℕ} (b : RootBracket m)
    (hn : Odd n) (hm : Odd m) (hnm : n ≤ m) {u : ℝ} (hu : 0 < u)
    (hr : altSum (16/u) (n+1) normalizedQ=0) : u ≤ b.uUpper := by
  obtain ⟨t,ht,htr⟩ := b.root
  have h : t ≤ 16/u := root_anti_le hn hm hnm (by positivity) (b.lower_pos.trans_le ht.1) hr htr
  have hu' := (le_div_iff₀ hu).mp (ht.1.trans h)
  exact (le_div_iff₀ b.lower_pos).mpr (by rwa [mul_comm])

private def crossingValue (a : ℤ) (u : ℝ) : ℝ := u^3+(a:ℝ)*u*(16-u)

lemma crossingValue_strict {a : ℤ} (ha : a ≤ 46) :
    StrictMonoOn (crossingValue a) (Set.Icc (383/24 : ℝ) 16) := by
  intro u hu v hv huv
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  have ha' : (a:ℝ) ≤ 46 := by exact_mod_cast ha
  have hs : 0 ≤ u+v-16 := by linarith [hu.1,hv.1]
  have hterm := mul_le_mul_of_nonneg_right ha' hs
  have hbig : 0 < v^2+u*v+u^2-(a:ℝ)*(u+v-16) := by
    have hup := mul_le_mul hu.1 hu.1 (by norm_num) hu0
    have hvp := mul_le_mul hv.1 hv.1 (by norm_num) hv0
    have hmix := mul_le_mul hu.1 hv.1 (by norm_num) hu0
    nlinarith [hu.2,hv.2]
  have hmul := mul_pos (sub_pos.mpr huv) hbig
  unfold crossingValue
  nlinarith only [hmul]

private def eligibleDegree (n : ℕ) : Prop := n % 8 = 3 ∨ n % 8 = 5
private instance : DecidablePred eligibleDegree := fun n => inferInstanceAs (Decidable (n % 8=3 ∨ n % 8=5))

private def followingDegree (n : ℕ) : ℕ := n + if n % 8=3 then 2 else 6

lemma adjacent_eligible {n m : ℕ} (hn : eligibleDegree n) (hm : eligibleDegree m)
    (hnm : n < m) : followingDegree n ≤ m := by
  unfold eligibleDegree at hn hm
  unfold followingDegree
  rcases hn with hn | hn <;> rcases hm with hm | hm <;> simp [hn] <;> omega

private structure HighCrossing (a c : ℤ) where
  before : ℕ
  after : ℕ
  before_eligible : eligibleDegree before
  after_eligible : eligibleDegree after
  adjacent : followingDegree before = after
  left : RootBracket before
  right : RootBracket after
  leftMem : left.uUpper ∈ Set.Icc (383/24:ℝ) 16
  rightMem : right.uLower ∈ Set.Icc (383/24:ℝ) 16
  before_val : crossingValue a left.uUpper < (c:ℝ)
  after_val : (c:ℝ) < crossingValue a right.uLower

private lemma odd_of_eligible {n : ℕ} (hn : eligibleDegree n) : Odd n := by
  unfold eligibleDegree at hn
  exact ⟨n/2,by omega⟩

theorem no_cubic_of_high_crossings
    (first : RootBracket 26115)
    (hfirst : first.uLower ∈ Set.Icc (383/24:ℝ) 16)
    (hmin : (4075:ℝ) < crossingValue (-46) first.uLower)
    (hcases : ∀ i : Fin 47, ∀ j : Fin 3,
       ((4076+8*(j.val:ℤ):ℤ):ℝ) < crossingValue (-46+2*(i.val:ℤ)) first.uLower ∨
         Nonempty (HighCrossing (-46+2*(i.val:ℤ)) (4076+8*(j.val:ℤ))))
    {n : ℕ} (hn : 26115 ≤ n) (he : eligibleDegree n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  have ho := odd_of_eligible he
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',hmiddle,u,hu,hu16,hr,hval⟩ :=
    cubic_candidate_with_root (by omega) ho hg hd hdiv
  have hbe := hmiddle (by omega)
  have haBounds := abs_lt.mp ha'
  have hcBounds := abs_lt.mp hc'
  have ha46 : a ≤ 46 := by omega
  have ha46' : (-46:ℤ) ≤ a := by omega
  have hU := first.lower_of_later (odd_of_eligible (by decide)) ho hn hu hr
  have hUm : u ∈ Set.Icc (383/24:ℝ) 16 := ⟨hfirst.1.trans hU,hu16.le⟩
  rw [hbe] at hval
  have hVal : (c:ℝ) = crossingValue a u := by
    dsimp [crossingValue]
    push_cast at hval
    linarith only [hval]
  have hlow : (4075:ℝ) < c := by
    rw [hVal]
    have hz : 0 ≤ first.uLower * (16-first.uLower) :=
      mul_nonneg (by linarith [hfirst.1]) (sub_nonneg.mpr hfirst.2)
    have haR : (-46:ℝ) ≤ a := by exact_mod_cast ha46'
    have hv : crossingValue (-46) first.uLower ≤ crossingValue a first.uLower := by
      unfold crossingValue
      push_cast
      have hh := mul_le_mul_of_nonneg_right haR hz
      linarith only [hh]
    exact (hmin.trans_le hv).trans_le ((crossingValue_strict ha46).monotoneOn hfirst hUm hU)
  have hlow' : (4075:ℤ) < c := by exact_mod_cast hlow
  let i : ℕ := ((a+46)/2).toNat
  let j : ℕ := ((c-4076)/8).toNat
  have hi : i < 47 := by dsimp [i]; omega
  have hj : j < 3 := by dsimp [j]; omega
  have hai : -46+2*(i:ℤ) = a := by dsimp [i]; omega
  have hcj : 4076+8*(j:ℤ) = c := by dsimp [j]; omega
  have hcase := hcases ⟨i,hi⟩ ⟨j,hj⟩
  change ((4076+8*(j:ℤ):ℤ):ℝ) < crossingValue (-46+2*(i:ℤ)) first.uLower ∨
      Nonempty (HighCrossing (-46+2*(i:ℤ)) (4076+8*(j:ℤ))) at hcase
  rw [hai,hcj] at hcase
  rcases hcase with hlt | hw
  · have h := (crossingValue_strict ha46).monotoneOn hfirst hUm hU
    rw [← hVal] at h
    exact (not_lt_of_ge h) hlt
  obtain ⟨w⟩ := hw
  by_cases hnw : n ≤ w.before
  · have hu' := w.left.upper_of_earlier ho (odd_of_eligible w.before_eligible) hnw hu hr
    have hv := (crossingValue_strict ha46).monotoneOn hUm w.leftMem hu'
    rw [← hVal] at hv
    exact (not_lt_of_ge hv) w.before_val
  · have hw : w.after ≤ n := w.adjacent ▸ adjacent_eligible w.before_eligible he (by omega)
    have hu' := w.right.lower_of_later (odd_of_eligible w.after_eligible) ho hw hu hr
    have hv := (crossingValue_strict ha46).monotoneOn w.rightMem hUm hu'
    rw [← hVal] at hv
    exact (not_lt_of_ge hv) w.after_val

end OMA.A115257Cubic

/- Construct a real bracket from two checked dyadic signs. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

private noncomputable def checkedRootBracket (n K L R : ℕ) (start : Interval)
    (hn : 127 ≤ n) (hm : Even (n+1)) (hk : K ≤ 100)
    (hL : 0 < L) (hlr : L ≤ R) (hstart : approxCoeff (n+1) anchor128 = start)
    (hPos : certifiedSignFrom (2^160) L (n+1) K 100 base100 start true = true)
    (hNeg : certifiedSignFrom (2^160) R (n+1) K 100 base100 start false = true) :
    RootBracket n := by
  have hI : Contains (2^160) start (normalizedQ (n+1)) := by
    rw [← hstart]
    exact approxCoeff_sound (by decide) (by omega) anchor128_sound
  let l : ℝ := (L:ℝ)/((2^160:ℤ):ℝ)
  let r : ℝ := (R:ℝ)/((2^160:ℤ):ℝ)
  have hl : 0 < l := div_pos (by exact_mod_cast hL) (by positivity)
  have hlr' : l ≤ r := div_le_div_of_nonneg_right (by exact_mod_cast hlr) (by positivity)
  have hp := certifiedSignFrom_pos (by decide) hm hk base100_sound hI hPos
  have hq := certifiedSignFrom_neg (by decide) hm hk base100_sound hI hNeg
  exact ⟨l,r,hl,hlr',by simpa only [l,Int.cast_natCast] using hp,by simpa only [r,Int.cast_natCast] using hq⟩

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26115 : RootBracket 26115 :=
  checkedRootBracket 26115 6 1462737837118494906620317926317939820593521098752 1462737837118494917712260678314947083689674145792
    ⟨682048608454586106605709779910274455323, 682048608454586106608043257272123860593⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26365 : RootBracket 26365 :=
  checkedRootBracket 26365 6 1462727167590651634734016921486281056778069213184 1462727167590651645825959673483288319874222260224
    ⟨669175987784418593088603688290364990136, 669175987784418593090893124848451783995⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26371 : RootBracket 26371 :=
  checkedRootBracket 26371 6 1462726913885381371431844307624709808044487213056 1462726913885381382523787059621717071140640260096
    ⟨668871535785621757248896938086277072746, 668871535785621757251185333029678115769⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26573 : RootBracket 26573 :=
  checkedRootBracket 26573 6 1462718436047334269455473426690906438564055089152 1462718436047334280547416178687913701660208136192
    ⟨658741681388815929444176821489749143841, 658741681388815929446430559393137545342⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26579 : RootBracket 26579 :=
  checkedRootBracket 26579 6 1462718186103980577704748183279407694787364519936 1462718186103980588796690935276414957883517566976
    ⟨658444321639075464810945184039648435926, 658444321639075464813197904592901167763⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket27405 : RootBracket 27405 :=
  checkedRootBracket 27405 6 1462684771357790763422321277528110475796482621440 1462684771357790774831176679582175089266811469824
    ⟨619353104288531410075501603236204469745, 619353104288531410077620581898331119212⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket27411 : RootBracket 27411 :=
  checkedRootBracket 27411 6 1462684535643621248767027472038025082160673718272 1462684535643621259858970224035032345256826765312
    ⟨619082009350388302850217948077436016098, 619082009350388302852335999248628401710⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket28445 : RootBracket 28445 :=
  checkedRootBracket 28445 6 1462645328126416686987106449849736124236392562688 1462645328126416698079049201846743387332545609728
    ⟨574894214681137524852694274827143529925, 574894214681137524854661147303368147515⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket28451 : RootBracket 28451 :=
  checkedRootBracket 28451 6 1462645108529586676484167231830954112535469490176 1462645108529586687893022633885018726005798338560
    ⟨574651776481294411103342264231786924649, 574651776481294411105308307259723005637⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket29491 : RootBracket 29491 :=
  checkedRootBracket 29491 6 1462608330494520189864361348651160193769297412096 1462608330494520200956304100648167456865450459136
    ⟨534838393979553892214814833929745902970, 534838393979553892216644664339380529442⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket29493 : RootBracket 29493 :=
  checkedRootBracket 29493 6 1462608262145471202078544677922905729163358896128 1462608262145471213170487429919912992259511943168
    ⟨534765862762679254952110661687107553768, 534765862762679254953940243947342699975⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket30539 : RootBracket 30539 :=
  checkedRootBracket 30539 6 1462573683721550167152747562943921200998333284352 1462573683721550178244690314940928464094486331392
    ⟨498762269807400700168212962282386248439, 498762269807400700169919366270479260015⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket30541 : RootBracket 30541 :=
  checkedRootBracket 30541 6 1462573619765320205908923280717873318141817257984 1462573619765320217000866032714880581237970305024
    ⟨498696951788425386656885972446635257303, 498696951788425386658592152963678390045⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket31589 : RootBracket 31589 :=
  checkedRootBracket 31589 6 1462541167594930480089981045701491565620807860224 1462541167594930491181923797698498828716960907264
    ⟨466157844735730136993225145453546889132, 466157844735730136994820000665119049120⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket31595 : RootBracket 31595 :=
  checkedRootBracket 31595 6 1462540987700059315044592290502615893399499177984 1462540987700059326136535042499623156495652225024
    ⟨465980820670190967435955093018366485065, 465980820670190967437549342581537170890⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket32643 : RootBracket 32643 :=
  checkedRootBracket 32643 6 1462510532417890160302282590815514483678334943232 1462510532417890171394225342812521746774487990272
    ⟨436542031775478988502781510852749957846, 436542031775478988504275042158314744478⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket32645 : RootBracket 32645 :=
  checkedRootBracket 32645 6 1462510476076866818490244494591464969478466437120 1462510476076866829582187246588472232574619484160
    ⟨436488546472163885203627933675406832272, 436488546472163885205121281992922189062⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket33699 : RootBracket 33699 :=
  checkedRootBracket 33699 6 1462481670680672984524823682387588863816416362496 1462481670680672995616766434384596126912569409536
    ⟨409612803477773892940630412251637960609, 409612803477773892942031811202080504768⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket33701 : RootBracket 33701 :=
  checkedRootBracket 33701 6 1462481617652262839418069614360433762927906914304 1462481617652262850510012366357441026024059961344
    ⟨409564189976625977949684377095360059270, 409564189976625977951085609725538911470⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket34757 : RootBracket 34757 :=
  checkedRootBracket 34757 6 1462454430632786694447060037744398680717279625216 1462454430632786705539002789741405943813432672256
    ⟨385056321337517960463034019702265896609, 385056321337517960464351404119945469993⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket34763 : RootBracket 34763 :=
  checkedRootBracket 34763 6 1462454280655019441102006909882539960700019671040 1462454280655019452193949661879547223796172718080
    ⟨384923419656081298942341348694931058742, 384923419656081298943658278419116444284⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket35819 : RootBracket 35819 :=
  checkedRootBracket 35819 6 1462428630260126484390056298190081052161618214912 1462428630260126495481999050187088315257771261952
    ⟨362562694037863240840777948020899523647, 362562694037863240842018375504074747887⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket35821 : RootBracket 35821 :=
  checkedRootBracket 35821 6 1462428583046401433184470965982374697822215733248 1462428583046401444276413717979381960918368780288
    ⟨362522210955117010383100159740683082482, 362522210955117010384340448720009819661⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket36883 : RootBracket 36883 :=
  checkedRootBracket 36883 6 1462404201742945436155305350430140165717315551232 1462404201742945447247248102427147428813468598272
    ⟨341946914061509284756239527968948361180, 341946914061509284757409423153874796645⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket36885 : RootBracket 36885 :=
  checkedRootBracket 36885 6 1462404157088747863288013650623350861798827884544 1462404157088747874379956402620358124894980931584
    ⟨341909834210059083734363252964672267688, 341909834210059083735533021289147897697⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket37949 : RootBracket 37949 :=
  checkedRootBracket 37949 6 1462381037022715715082538825444298746972187131904 1462381037022715726174481577441306010068340178944
    ⟨323006727952298611246507316511461504748, 323006727952298611247612412069254032679⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket37955 : RootBracket 37955 :=
  checkedRootBracket 37955 6 1462380910147820008076814871650575094522060996608 1462380910147820019168757623647582357618214043648
    ⟨322904617335781503917767046364104063655, 322904617335781503918871792573171158299⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket39019 : RootBracket 39019 :=
  checkedRootBracket 39019 6 1462358999061478710188248347381683693730226241536 1462358999061478721280191099378690956826379288576
    ⟨305535016725675196707037183415668687033, 305535016725675196708082503405980073356⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket39021 : RootBracket 39021 :=
  checkedRootBracket 39021 6 1462358958947214029541824450679138086582740844544 1462358958947214040633767202676145349678893891584
    ⟨305503698772353640783820936807890100913, 305503698772353640784866149650801449438⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket40085 : RootBracket 40085 :=
  checkedRootBracket 40085 6 1462338159134268087892214382613396359361553498112 1462338159134268098984157134610403622457706545152
    ⟨289501252376988302117801845178023661499, 289501252376988302118792309215740020770⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket40091 : RootBracket 40091 :=
  checkedRootBracket 40091 6 1462338044824961168966762369644278243444823949312 1462338044824961180058705121641285506540976996352
    ⟨289414609133260112419146258438756676480, 289414609133260112420136426045917660762⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket41163 : RootBracket 41163 :=
  checkedRootBracket 41163 6 1462318131450259000579922064099900399667115982848 1462318131450259011671864816096907662763269029888
    ⟨274537141003722102832172160061647983106, 274537141003722102833111427726119289538⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket41165 : RootBracket 41165 :=
  checkedRootBracket 41165 6 1462318095222143167544491422400638233681760092160 1462318095222143178636434174397645496777913139200
    ⟨274510465951094272862608879777875821621, 274510465951094272863548056179597433099⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket42237 : RootBracket 42237 :=
  checkedRootBracket 42237 6 1462299147713377238933946845388443007453258317824 1462299147713377250025889597385450270549411364864
    ⟨260753345601109081560147160000487474825, 260753345601109081561039269479847546578⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket42243 : RootBracket 42243 :=
  checkedRootBracket 42243 6 1462299044243152687583086245256428598086594461696 1462299044243152698675028997253435861182747508736
    ⟨260679281316273544779958602183741953579, 260679281316273544780850458268652065394⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket43315 : RootBracket 43315 :=
  checkedRootBracket 43315 6 1462280996255024710596370461232489281652514619392 1462280996255024722005225863286553895122843467776
    ⟨247936354222633988450078436124773531959, 247936354222633988450926695123599001091⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket43317 : RootBracket 43317 :=
  checkedRootBracket 43317 6 1462280963379155511280370901361624957307760672768 1462280963379155522372313653358632220403913719808
    ⟨247913460547621339244676827208901521850, 247913460547621339245525007882118362295⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket44395 : RootBracket 44395 :=
  checkedRootBracket 44395 6 1462263654356811260678014348752309636928737640448 1462263654356811271769957100749316900024890687488
    ⟨236020388201019669747073736125496721233, 236020388201019669747881227301308802956⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket44397 : RootBracket 44397 :=
  checkedRootBracket 44397 6 1462263622988270264446007996135631671573291728896 1462263622988270275537950748132638934669444775936
    ⟨235999124923404655367748411354804216342, 235999124923404655368555829783049133050⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket45477 : RootBracket 45477 :=
  checkedRootBracket 45477 6 1462247068323867850120845771072120765734786695168 1462247068323867861212788523069128028830939742208
    ⟨224923473670871585559036127680803533470, 224923473670871585559805653235805756961⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket45483 : RootBracket 45483 :=
  checkedRootBracket 45483 6 1462246978447066295972125694893495103675034501120 1462246978447066307064068446890502366771187548160
    ⟨224864137056298907888073482108918767611, 224864137056298907888842804656913693107⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket46557 : RootBracket 46557 :=
  checkedRootBracket 46557 6 1462231246439840707462728943479395105240493588480 1462231246439840718554671695476402368336646635520
    ⟨214609598295236168767774345636527491208, 214609598295236168768508584564735601417⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket46563 : RootBracket 46563 :=
  checkedRootBracket 46563 6 1462231160495149418692107698514613475351656923136 1462231160495149429784050450511620738447809970176
    ⟨214554295600091566474867156954439947160, 214554295600091566475601206676797375276⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket47645 : RootBracket 47645 :=
  checkedRootBracket 47645 6 1462215999388023952648962665072433397330251612160 1462215999388023963740905417069440660426404659200
    ⟨204920377403153819464371724732118902074, 204920377403153819465072814149683097657⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket47651 : RootBracket 47651 :=
  checkedRootBracket 47651 6 1462215917145760431618612126823947623230028644352 1462215917145760442710554878820954886326181691392
    ⟨204868777103730402184597596470792495389, 204868777103730402185298509349428121026⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket50915 : RootBracket 50915 :=
  checkedRootBracket 50915 6 1462173922190502003494175981726761021551578972160 1462173922190502014586118733723768284647732019200
    ⟨179444526559725487380776990341759831018, 179444526559725487381390919811367105635⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket50917 : RootBracket 50917 :=
  checkedRootBracket 50917 6 1462173898033580904506471356252832557342184701952 1462173898033580915598414108249839820438337748992
    ⟨179430430263729742389066925720154872090, 179430430263729742389680806962425877330⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket54197 : RootBracket 54197 :=
  checkedRootBracket 54197 6 1462136572805316185349278733633806336968146026496 1462136572805316196441221485630813600064299073536
    ⟨158369992443424141280716503710494816593, 158369992443424141281258331356768209902⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket54203 : RootBracket 54203 :=
  checkedRootBracket 54203 6 1462136508478814687714427925318669689822010933248 1462136508478814698806370677315676952918163980288
    ⟨158334933908696407285432247794847778407, 158334933908696407285973955496155207863⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket57501 : RootBracket 57501 :=
  checkedRootBracket 57501 6 1462103091728326356848743079733372486631804633088 1462103091728326367940685831730379749727957680128
    ⟨140693518949296822034099722464304804407, 140693518949296822034581073994617287268⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket57507 : RootBracket 57507 :=
  checkedRootBracket 57507 6 1462103034268745350865496560923854301959659978752 1462103034268745362274351962977918915429988827136
    ⟨140664162758737905221631207013488954240, 140664162758737905222112458108135635239⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket60813 : RootBracket 60813 :=
  checkedRootBracket 60813 6 1462073021932217760435191977797836200685799997440 1462073021932217771527134729794843463781953044480
    ⟨125786307180785545810399807459029095485, 125786307180785545810830157285417667641⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket60819 : RootBracket 60819 :=
  checkedRootBracket 60819 6 1462072970296019723136346946075764486954534567936 1462072970296019734228289698072771750050687614976
    ⟨125761490578971010567261971183905241574, 125761490578971010567692236105819536652⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket64141 : RootBracket 64141 :=
  checkedRootBracket 64141 6 1462045798918735309092719256829756755630373208064 1462045798918735320184662008826764018726526255104
    ⟨113072234626518417162023127188127980634, 113072234626518417162409978647809939064⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket64147 : RootBracket 64147 :=
  checkedRootBracket 64147 6 1462045752275293897908514605316452860311745069056 1462045752275293909000457357313460123407898116096
    ⟨113051083692109714534872611930027502566, 113051083692109714535259391026499547703⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket67485 : RootBracket 67485 :=
  checkedRootBracket 67485 6 1462021032197339345425093785158757220120893849600 1462021032197339356517036537155764483217046896640
    ⟨102144271237200672134482372537966677716, 102144271237200672134831836405526908399⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket67491 : RootBracket 67491 :=
  checkedRootBracket 67491 6 1462020989866634586207225691144885096025581158400 1462020989866634597299168443141892359121734205440
    ⟨102126111078635519031178316529617182957, 102126111078635519031527718266240741255⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket70843 : RootBracket 70843 :=
  checkedRootBracket 70843 6 1461998412872855832723626211299090587423357272064 1461998412872855843815568963296097850519510319104
    ⟨92690584747207220651713976893773285105, 92690584747207220652031097079172202302⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket70845 : RootBracket 70845 :=
  checkedRootBracket 70845 6 1461998400011449946431824914671751645270372253696 1461998400011449957523767666668758908366525300736
    ⟨92685351511245915808877405057583834969, 92685351511245915809194507338631810683⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket74205 : RootBracket 74205 :=
  checkedRootBracket 74205 6 1461977728953258411129274564706151501560822104064 1461977728953258422221217316703158764656975151104
    ⟨84481978059002783034121751684202617555, 84481978059002783034410787950593691670⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket74211 : RootBracket 74211 :=
  checkedRootBracket 74211 6 1461977693640635052077790884460072185579127701504 1461977693640635063169733636457079448675280748544
    ⟨84468318081941732741270765853148552519, 84468318081941732741559755384971385864⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket77587 : RootBracket 77587 :=
  checkedRootBracket 77587 6 1461958652697717039203482012089820178832655646720 1461958652697717050295424764086827441928808693760
    ⟨77277546037281436693133464194684018780, 77277546037281436693397852101970949832⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket77589 : RootBracket 77589 :=
  checkedRootBracket 77589 6 1461958641886930616265348736559021529418747084800 1461958641886930627357291488556028792514900131840
    ⟨77273562228666738947918578928224512560, 77273562228666738948182953205797811616⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket80973 : RootBracket 80973 :=
  checkedRootBracket 80973 6 1461941081639436798609373106003460765929200156672 1461941081639436809701315858000468029025353203712
    ⟨70949859975145051731501953273037013227, 70949859975145051731744692412192386075⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket80979 : RootBracket 80979 :=
  checkedRootBracket 80979 6 1461941051750208430277280801401966632016596172800 1461941051750208441369223553398973895112749219840
    ⟨70939346759435734166059409818974149765, 70939346759435734166302112989504187362⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket84373 : RootBracket 84373 :=
  checkedRootBracket 84373 6 1461924796149792403106554167168480866517131460608 1461924796149792414198496919165488129613284507648
    ⟨65347010205276126282119443004284562637, 65347010205276126282343013241197826706⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket84379 : RootBracket 84379 :=
  checkedRootBracket 84379 6 1461924768519796136028970139229027640433709154304 1461924768519796147120912891226034903529862201344
    ⟨65337717358216235773791959428830616561, 65337717358216235774015497872337996382⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket87787 : RootBracket 87787 :=
  checkedRootBracket 87787 6 1461909658580041311919724766152336256110130364416 1461909658580041323011667518149343519206283411456
    ⟨60363295216454259044249013306924462857, 60363295216454259044455532873313413811⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket87789 : RootBracket 87789 :=
  checkedRootBracket 87789 6 1461909650042053705615411910709562033463105683456 1461909650042053716707354662706569296559258730496
    ⟨60360544917882636577208663243813205308, 60360544917882636577415173400668325895⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket91205 : RootBracket 91205 :=
  checkedRootBracket 91205 6 1461895590060730196874484210472856729158017875968 1461895590060730207966426962469863992254170923008
    ⟨55923798556963845184977443266984468967, 55923798556963845185168774084617814595⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket91211 : RootBracket 91211 :=
  checkedRootBracket 91211 6 1461895566251259011187033027488086002341207080960 1461895566251259022278975779485093265437360128000
    ⟨55916441422898640543274408100100595005, 55916441422898640543465713746938814835⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket94637 : RootBracket 94637 :=
  checkedRootBracket 94637 6 1461882442827229956352122486535438128453422940160 1461882442827229967444065238532445391549575987200
    ⟨51941273071304123286052267896026341072, 51941273071304123286229973389967828382⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket94643 : RootBracket 94643 :=
  checkedRootBracket 94643 6 1461882420641133812163546128914200777175269900288 1461882420641133823255488880911208040271422947328
    ⟨51934687641651376956328508412136112432, 51934687641651376956506191375497194990⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket98077 : RootBracket 98077 :=
  checkedRootBracket 98077 6 1461870149023225406685433684737523832605366026240 1461870149023225417777376436734531095701519073280
    ⟨48361603954355296827443985163924785863, 48361603954355296827609443617488552465⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket98083 : RootBracket 98083 :=
  checkedRootBracket 98083 6 1461870128301179592512169206907919585429784887296 1461870128301179603604111958904926848525937934336
    ⟨48355687415475739310353905544432098759, 48355687415475739310519343755876220499⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket101525 : RootBracket 101525 :=
  checkedRootBracket 101525 6 1461858627164362804306664417267167926851301539840 1461858627164362815398607169264175189947454586880
    ⟨45132514959872775157071111491636658315, 45132514959872775157225522336606815803⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket101531 : RootBracket 101531 :=
  checkedRootBracket 101531 6 1461858607767249307519789263023182022655105564672 1461858607767249318611732015020189285751258611712
    ⟨45127180968192008995758788034095181495, 45127180968192008995913180630001150488⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket104981 : RootBracket 104981 :=
  checkedRootBracket 104981 6 1461847805885134772820504067712418744794739638272 1461847805885134783912446819709426007890892685312
    ⟨42209924767442608400722149570313402922, 42209924767442608400866561424057038489⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket104987 : RootBracket 104987 :=
  checkedRootBracket 104987 6 1461847787690932236596622559168768509032636874752 1461847787690932247688565311165775772128789921792
    ⟨42205100391243070934899522629032711138, 42205100391243070935043917977247991221⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket108445 : RootBracket 108445 :=
  checkedRootBracket 108445 6 1461837622409616896723335292354950870195700236288 1461837622409616907815278044351958133291853283328
    ⟨39556453934607230735509997130448950233, 39556453934607230735645330724898459082⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket108451 : RootBracket 108451 :=
  checkedRootBracket 108451 6 1461837605310848611050754838052051906754206760960 1461837605310848622142697590049059169850359808000
    ⟨39552077237254221261414874400298071297, 39552077237254221261550193020852660758⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket111917 : RootBracket 111917 :=
  checkedRootBracket 111917 6 1461828021292083672612450988946054121546955358208 1461828021292083683704393740943061384643108405248
    ⟨37140239651630323951195658000007783451, 37140239651630323951322725055590687134⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket111923 : RootBracket 111923 :=
  checkedRootBracket 111923 6 1461828005193710048124025642199708976313813434368 1461828005193710059215968394196716239409966481408
    ⟨37136257767126804304190854238011835352, 37136257767126804304317907670464024766⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket115397 : RootBracket 115397 :=
  checkedRootBracket 115397 6 1461818953373431285461984571514479461228668256256 1461818953373431296553927323511486724324821303296
    ⟨34933987882930887265323107440812346156, 34933987882930887265442626297494198729⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket115403 : RootBracket 115403 :=
  checkedRootBracket 115403 6 1461818938191098946062397619859897517136846782464 1461818938191098957154340371856904780232999829504
    ⟨34930355472556656558258997751537960810, 34930355472556656558378504180736973970⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket118885 : RootBracket 118885 :=
  checkedRootBracket 118885 6 1461810374911387286008600581476946948103350517760 1461810374911387297100543333473954211199503564800
    ⟨32914210092765516505409298792122170252, 32914210092765516505521907429076434404⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket118891 : RootBracket 118891 :=
  checkedRootBracket 118891 6 1461810360569966231297597200559566241488357556224 1461810360569966242389539952556573504584510603264
    ⟨32910888099034756724681883559568475993, 32910888099034756724794480831061289388⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket122381 : RootBracket 122381 :=
  checkedRootBracket 122381 6 1461802246851596570460552019633096847428209868800 1461802246851596581552494771630104110524362915840
    ⟨31060604604421628518744411805785286164, 31060604604421628518850678744521514475⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket122387 : RootBracket 122387 :=
  checkedRootBracket 122387 6 1461802233283951533593893916939287571747928276992 1461802233283951545002749318993352185218257125376
    ⟨31057559238735603589311241466702429474, 31057559238735603589417497986398432787⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket125885 : RootBracket 125885 :=
  checkedRootBracket 125885 6 1461794534213617241372167672062827287528154857472 1461794534213617252464110424059834550624307904512
    ⟨29355552110604316706358169343606020244, 29355552110604316706458602825099219094⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket125891 : RootBracket 125891 :=
  checkedRootBracket 125891 6 1461794521359570592097408716683734952678768246784 1461794521359570603189351468680742215774921293824
    ⟨29352754025880326937927610623583385742, 29352754025880326938028034532053080064⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket129397 : RootBracket 129397 :=
  checkedRootBracket 129397 6 1461787205571196468335497325254043830305012318208 1461787205571196479427440077251051093401165365248
    ⟨27783701892282061786325377191606386839, 27783701892282061786420432937766346238⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket129403 : RootBracket 129403 :=
  checkedRootBracket 129403 6 1461787193376648665507239568055011414133547466752 1461787193376648676599182320052018677229700513792
    ⟨27781125502965509750162783342243609547, 27781125502965509750257830273861509976⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket132917 : RootBracket 132917 :=
  checkedRootBracket 132917 6 1461780232610328865962263243047503932290192375808 1461780232610328877054205995044511195386345422848
    ⟨26331630582090453328210088234472079861, 26331630582090453328300176042147712396⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket132923 : RootBracket 132923 :=
  checkedRootBracket 132923 6 1461780221026509202196774569797424691817180299264 1461780221026509213288717321794431954913333346304
    ⟨26329253502331252849329824203741051063, 26329253502331252849419903878767871406⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket136437 : RootBracket 136437 :=
  checkedRootBracket 136437 6 1461773604442831701843406471434748995485877403648 1461773604442831713252261873488813608956206252032
    ⟨24990489647143371785488033152241650810, 24990489647143371785573532544997942682⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket136443 : RootBracket 136443 :=
  checkedRootBracket 136443 6 1461773593424420484196867067863854793198332280832 1461773593424420495288809819860862056294485327872
    ⟨24988291837722925590353358970093463597, 24988291837722925590438850843534468116⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket139971 : RootBracket 139971 :=
  checkedRootBracket 139971 6 1461767271313669362313232992154229007297892319232 1461767271313669373405175744151236270394045366272
    ⟨23744510393728311971093474589356420861, 23744510393728311971174711141685890489⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket139973 : RootBracket 139973 :=
  checkedRootBracket 139973 6 1461767267816270448588343112064856626490542915584 1461767267816270459680285864061863889586695962624
    ⟨23743831861008271636394441608744547003, 23743831861008271636475675839625483695⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket143509 : RootBracket 143509 :=
  checkedRootBracket 143509 6 1461761230472938578756550227123065452607121129472 1461761230472938589848492979120072715703274176512
    ⟨22588184265648712336311248463318614907, 22588184265648712336388528903415992233⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket143515 : RootBracket 143515 :=
  checkedRootBracket 143515 6 1461761220470745922353584810891103274302462492672 1461761220470745933445527562888110537398615539712
    ⟨22586295616545352546228139249846403895, 22586295616545352546305413228351641691⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket147053 : RootBracket 147053 :=
  checkedRootBracket 147053 6 1461755458709846870596391507127614301344895074304 1461755458709846881688334259124621564441048121344
    ⟨21512558162871930571586273235735024306, 21512558162871930571659873660757917324⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket147059 : RootBracket 147059 :=
  checkedRootBracket 147059 6 1461755449164192720527568230282211491752154497024 1461755449164192731619510982279218754848307544064
    ⟨21510802795439308539001750643391631473, 21510802795439308539075345062815927886⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket150597 : RootBracket 150597 :=
  checkedRootBracket 150597 6 1461749947342463603995362093793555344779552751616 1461749947342463615087304845790562607875705798656
    ⟨20511972245281461542581951935265239134, 20511972245281461542652129078489239458⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket150603 : RootBracket 150603 :=
  checkedRootBracket 150603 6 1461749938222405505496540563030892912011756175360 1461749938222405516588483315027900175107909222400
    ⟨20510337907930700610187405172275101962, 20510337907930700610257576723977966767⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket154157 : RootBracket 154157 :=
  checkedRootBracket 154157 6 1461744655662233645107744618016551471996844638208 1461744655662233656199687370013558735092997685248
    ⟨19575541189602308494248749157494971708, 19575541189602308494315722510487200684⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket154163 : RootBracket 154163 :=
  checkedRootBracket 154163 6 1461744646941314752159723609648409965451271995392 1461744646941314763251666361645417228547425042432
    ⟨19574017481273874724746702383898381619, 19574017481273874724813670523862028193⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Complete kernel proof of cubic exclusion above degree 26112. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_0_0 : HighCrossing (-46) 4076 where
  before := 26573
  after := 26579
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket26573
  right := highBracket26579
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket26573, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket26579, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket26573]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26579]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_0_1 : HighCrossing (-46) 4084 where
  before := 46557
  after := 46563
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket46557
  right := highBracket46563
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket46557, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket46563, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket46557]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket46563]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_0_2 : HighCrossing (-46) 4092 where
  before := 154157
  after := 154163
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket154157
  right := highBracket154163
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket154157, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket154163, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket154157]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket154163]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_1_1 : HighCrossing (-44) 4084 where
  before := 45477
  after := 45483
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket45477
  right := highBracket45483
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket45477, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket45483, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket45477]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket45483]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_1_2 : HighCrossing (-44) 4092 where
  before := 150597
  after := 150603
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket150597
  right := highBracket150603
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket150597, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket150603, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket150597]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket150603]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_2_1 : HighCrossing (-42) 4084 where
  before := 44395
  after := 44397
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket44395
  right := highBracket44397
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket44395, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket44397, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket44395]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket44397]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_2_2 : HighCrossing (-42) 4092 where
  before := 147053
  after := 147059
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket147053
  right := highBracket147059
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket147053, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket147059, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket147053]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket147059]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_3_1 : HighCrossing (-40) 4084 where
  before := 43315
  after := 43317
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket43315
  right := highBracket43317
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket43315, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket43317, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket43315]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket43317]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_3_2 : HighCrossing (-40) 4092 where
  before := 143509
  after := 143515
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket143509
  right := highBracket143515
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket143509, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket143515, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket143509]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket143515]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_4_1 : HighCrossing (-38) 4084 where
  before := 42237
  after := 42243
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket42237
  right := highBracket42243
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket42237, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket42243, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket42237]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket42243]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_4_2 : HighCrossing (-38) 4092 where
  before := 139971
  after := 139973
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket139971
  right := highBracket139973
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket139971, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket139973, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket139971]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket139973]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_5_1 : HighCrossing (-36) 4084 where
  before := 41163
  after := 41165
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket41163
  right := highBracket41165
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket41163, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket41165, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket41163]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket41165]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_5_2 : HighCrossing (-36) 4092 where
  before := 136437
  after := 136443
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket136437
  right := highBracket136443
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket136437, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket136443, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket136437]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket136443]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_6_1 : HighCrossing (-34) 4084 where
  before := 40085
  after := 40091
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket40085
  right := highBracket40091
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket40085, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket40091, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket40085]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket40091]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_6_2 : HighCrossing (-34) 4092 where
  before := 132917
  after := 132923
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket132917
  right := highBracket132923
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket132917, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket132923, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket132917]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket132923]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_7_1 : HighCrossing (-32) 4084 where
  before := 39019
  after := 39021
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket39019
  right := highBracket39021
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket39019, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket39021, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket39019]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket39021]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_7_2 : HighCrossing (-32) 4092 where
  before := 129397
  after := 129403
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket129397
  right := highBracket129403
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket129397, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket129403, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket129397]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket129403]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_8_1 : HighCrossing (-30) 4084 where
  before := 37949
  after := 37955
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket37949
  right := highBracket37955
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket37949, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket37955, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket37949]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket37955]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_8_2 : HighCrossing (-30) 4092 where
  before := 125885
  after := 125891
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket125885
  right := highBracket125891
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket125885, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket125891, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket125885]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket125891]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_9_1 : HighCrossing (-28) 4084 where
  before := 36883
  after := 36885
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket36883
  right := highBracket36885
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket36883, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket36885, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket36883]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket36885]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_9_2 : HighCrossing (-28) 4092 where
  before := 122381
  after := 122387
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket122381
  right := highBracket122387
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket122381, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket122387, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket122381]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket122387]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_10_1 : HighCrossing (-26) 4084 where
  before := 35819
  after := 35821
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket35819
  right := highBracket35821
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket35819, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket35821, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket35819]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket35821]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_10_2 : HighCrossing (-26) 4092 where
  before := 118885
  after := 118891
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket118885
  right := highBracket118891
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket118885, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket118891, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket118885]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket118891]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_11_1 : HighCrossing (-24) 4084 where
  before := 34757
  after := 34763
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket34757
  right := highBracket34763
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket34757, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket34763, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket34757]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket34763]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_11_2 : HighCrossing (-24) 4092 where
  before := 115397
  after := 115403
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket115397
  right := highBracket115403
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket115397, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket115403, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket115397]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket115403]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_12_1 : HighCrossing (-22) 4084 where
  before := 33699
  after := 33701
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket33699
  right := highBracket33701
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket33699, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket33701, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket33699]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket33701]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_12_2 : HighCrossing (-22) 4092 where
  before := 111917
  after := 111923
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket111917
  right := highBracket111923
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket111917, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket111923, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket111917]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket111923]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_13_1 : HighCrossing (-20) 4084 where
  before := 32643
  after := 32645
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket32643
  right := highBracket32645
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket32643, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket32645, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket32643]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket32645]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_13_2 : HighCrossing (-20) 4092 where
  before := 108445
  after := 108451
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket108445
  right := highBracket108451
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket108445, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket108451, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket108445]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket108451]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_14_1 : HighCrossing (-18) 4084 where
  before := 31589
  after := 31595
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket31589
  right := highBracket31595
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket31589, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket31595, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket31589]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket31595]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_14_2 : HighCrossing (-18) 4092 where
  before := 104981
  after := 104987
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket104981
  right := highBracket104987
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket104981, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket104987, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket104981]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket104987]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_15_1 : HighCrossing (-16) 4084 where
  before := 30539
  after := 30541
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket30539
  right := highBracket30541
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket30539, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket30541, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket30539]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket30541]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_15_2 : HighCrossing (-16) 4092 where
  before := 101525
  after := 101531
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket101525
  right := highBracket101531
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket101525, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket101531, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket101525]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket101531]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_16_1 : HighCrossing (-14) 4084 where
  before := 29491
  after := 29493
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket29491
  right := highBracket29493
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket29491, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket29493, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket29491]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket29493]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_16_2 : HighCrossing (-14) 4092 where
  before := 98077
  after := 98083
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket98077
  right := highBracket98083
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket98077, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket98083, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket98077]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket98083]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_17_1 : HighCrossing (-12) 4084 where
  before := 28445
  after := 28451
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket28445
  right := highBracket28451
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket28445, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket28451, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket28445]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket28451]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_17_2 : HighCrossing (-12) 4092 where
  before := 94637
  after := 94643
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket94637
  right := highBracket94643
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket94637, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket94643, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket94637]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket94643]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_18_1 : HighCrossing (-10) 4084 where
  before := 27405
  after := 27411
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket27405
  right := highBracket27411
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket27405, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket27411, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket27405]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket27411]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_18_2 : HighCrossing (-10) 4092 where
  before := 91205
  after := 91211
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket91205
  right := highBracket91211
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket91205, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket91211, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket91205]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket91211]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_19_1 : HighCrossing (-8) 4084 where
  before := 26365
  after := 26371
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket26365
  right := highBracket26371
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket26365, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket26371, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket26365]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26371]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_19_2 : HighCrossing (-8) 4092 where
  before := 87787
  after := 87789
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket87787
  right := highBracket87789
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket87787, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket87789, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket87787]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket87789]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_20_2 : HighCrossing (-6) 4092 where
  before := 84373
  after := 84379
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket84373
  right := highBracket84379
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket84373, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket84379, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket84373]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket84379]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_21_2 : HighCrossing (-4) 4092 where
  before := 80973
  after := 80979
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket80973
  right := highBracket80979
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket80973, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket80979, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket80973]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket80979]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_22_2 : HighCrossing (-2) 4092 where
  before := 77587
  after := 77589
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket77587
  right := highBracket77589
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket77587, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket77589, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket77587]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket77589]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_23_2 : HighCrossing (0) 4092 where
  before := 74205
  after := 74211
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket74205
  right := highBracket74211
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket74205, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket74211, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket74205]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket74211]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_24_2 : HighCrossing (2) 4092 where
  before := 70843
  after := 70845
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket70843
  right := highBracket70845
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket70843, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket70845, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket70843]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket70845]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_25_2 : HighCrossing (4) 4092 where
  before := 67485
  after := 67491
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket67485
  right := highBracket67491
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket67485, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket67491, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket67485]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket67491]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_26_2 : HighCrossing (6) 4092 where
  before := 64141
  after := 64147
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket64141
  right := highBracket64147
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket64141, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket64147, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket64141]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket64147]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_27_2 : HighCrossing (8) 4092 where
  before := 60813
  after := 60819
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket60813
  right := highBracket60819
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket60813, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket60819, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket60813]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket60819]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_28_2 : HighCrossing (10) 4092 where
  before := 57501
  after := 57507
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket57501
  right := highBracket57507
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket57501, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket57507, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket57501]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket57507]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_29_2 : HighCrossing (12) 4092 where
  before := 54197
  after := 54203
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket54197
  right := highBracket54203
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket54197, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket54203, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket54197]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket54203]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_30_2 : HighCrossing (14) 4092 where
  before := 50915
  after := 50917
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket50915
  right := highBracket50917
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket50915, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket50917, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket50915]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket50917]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_31_2 : HighCrossing (16) 4092 where
  before := 47645
  after := 47651
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket47645
  right := highBracket47651
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket47645, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket47651, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket47645]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket47651]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_32_2 : HighCrossing (18) 4092 where
  before := 44395
  after := 44397
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket44395
  right := highBracket44397
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket44395, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket44397, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket44395]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket44397]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_33_2 : HighCrossing (20) 4092 where
  before := 41163
  after := 41165
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket41163
  right := highBracket41165
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket41163, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket41165, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket41163]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket41165]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_34_2 : HighCrossing (22) 4092 where
  before := 37949
  after := 37955
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket37949
  right := highBracket37955
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket37949, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket37955, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket37949]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket37955]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_35_2 : HighCrossing (24) 4092 where
  before := 34757
  after := 34763
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket34757
  right := highBracket34763
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket34757, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket34763, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket34757]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket34763]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_36_2 : HighCrossing (26) 4092 where
  before := 31589
  after := 31595
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket31589
  right := highBracket31595
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket31589, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket31595, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket31589]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket31595]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_37_2 : HighCrossing (28) 4092 where
  before := 28445
  after := 28451
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket28445
  right := highBracket28451
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket28445, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket28451, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket28445]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket28451]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma checked_crossings (i : Fin 47) (j : Fin 3) :
    ((4076+8*(j.val:ℤ):ℤ):ℝ) < crossingValue (-46+2*(i.val:ℤ)) highBracket26115.uLower ∨
      Nonempty (HighCrossing (-46+2*(i.val:ℤ)) (4076+8*(j.val:ℤ))) := by
  fin_cases i <;> fin_cases j
  · exact Or.inr ⟨crossing_0_0⟩
  · exact Or.inr ⟨crossing_0_1⟩
  · exact Or.inr ⟨crossing_0_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_1_1⟩
  · exact Or.inr ⟨crossing_1_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_2_1⟩
  · exact Or.inr ⟨crossing_2_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_3_1⟩
  · exact Or.inr ⟨crossing_3_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_4_1⟩
  · exact Or.inr ⟨crossing_4_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_5_1⟩
  · exact Or.inr ⟨crossing_5_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_6_1⟩
  · exact Or.inr ⟨crossing_6_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_7_1⟩
  · exact Or.inr ⟨crossing_7_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_8_1⟩
  · exact Or.inr ⟨crossing_8_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_9_1⟩
  · exact Or.inr ⟨crossing_9_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_10_1⟩
  · exact Or.inr ⟨crossing_10_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_11_1⟩
  · exact Or.inr ⟨crossing_11_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_12_1⟩
  · exact Or.inr ⟨crossing_12_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_13_1⟩
  · exact Or.inr ⟨crossing_13_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_14_1⟩
  · exact Or.inr ⟨crossing_14_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_15_1⟩
  · exact Or.inr ⟨crossing_15_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_16_1⟩
  · exact Or.inr ⟨crossing_16_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_17_1⟩
  · exact Or.inr ⟨crossing_17_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_18_1⟩
  · exact Or.inr ⟨crossing_18_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_19_1⟩
  · exact Or.inr ⟨crossing_19_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_20_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_21_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_22_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_23_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_24_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_25_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_26_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_27_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_28_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_29_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_30_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_31_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_32_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_33_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_34_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_35_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_36_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_37_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
/-- No monic rational cubic divides the A115257 polynomial in large odd degree. -/
theorem no_cubic_above_26112 {n : ℕ} (hn : 26112 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  obtain ⟨_,he⟩ := bounded_cubic_cases (by omega) ho hg hd hdiv
  have hel : eligibleDegree n := he
  have hn' : 26115 ≤ n := by omega
  have hfirst : highBracket26115.uLower ∈ Set.Icc (383/24:ℝ) 16 := by
    norm_num [RootBracket.uLower, checkedRootBracket, highBracket26115, Set.mem_Icc]
  have hmin : (4075:ℝ) < crossingValue (-46) highBracket26115.uLower := by
    norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115]
  exact no_cubic_of_high_crossings highBracket26115 hfirst hmin checked_crossings hn' hel hg hd hdiv

end OMA.A115257Cubic

/- Exclusion from adjacent brackets within one odd residue class. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257

private def bandValue (a d : ℤ) (u : ℝ) : ℝ := crossingValue a u+(d:ℝ)*u

lemma bandValue_strict {a d : ℤ} (ha : a ≤ 46) (hd : -6 ≤ d) :
    StrictMonoOn (bandValue a d) (Set.Icc (159/10:ℝ) 16) := by
  intro u hu v hv huv
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  have ha' : (a:ℝ) ≤ 46 := by exact_mod_cast ha
  have hd' : (-6:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 ≤ u+v-16 := by linarith [hu.1,hv.1]
  have hterm := mul_le_mul_of_nonneg_right ha' hs
  have hbig : 0 < v^2+u*v+u^2-(a:ℝ)*(u+v-16)+(d:ℝ) := by
    have hup := mul_le_mul hu.1 hu.1 (by norm_num) hu0
    have hvp := mul_le_mul hv.1 hv.1 (by norm_num) hv0
    have hmix := mul_le_mul hu.1 hv.1 (by norm_num) hu0
    nlinarith [hu.2,hv.2]
  have hmul := mul_pos (sub_pos.mpr huv) hbig
  unfold bandValue crossingValue
  nlinarith only [hmul]

private structure MiddleCrossing (r : ℕ) (a d c : ℤ) where
  before : ℕ
  before_residue : before % 8 = r
  left : RootBracket before
  right : RootBracket (before+8)
  leftMem : left.uUpper ∈ Set.Icc (159/10:ℝ) 16
  rightMem : right.uLower ∈ Set.Icc (159/10:ℝ) 16
  before_val : bandValue a d left.uUpper < (c:ℝ)
  after_val : (c:ℝ) < bandValue a d right.uLower

private lemma odd_of_residue {r n : ℕ} (hr : r=3 ∨ r=5) (hn : n%8=r) : Odd n :=
  ⟨n/2,by omega⟩

theorem no_cubic_in_middle_band {p q D r B : ℕ} (hD : 0 < D) (hB : B ≤ 6)
    (hnum : (48:ℝ)*(16/((D:ℝ)+1)) < (B:ℝ)) (hr : r=3 ∨ r=5)
    (hp : p%8=r) (hq : q%8=r)
    (first : RootBracket p) (last : RootBracket q)
    (hfirst : first.uLower ∈ Set.Icc (159/10:ℝ) 16)
    (hlast : last.uUpper ∈ Set.Icc (159/10:ℝ) 16)
    {offsets : List ℤ}
    (hOffset : ∀ d : ℤ, |d| < (B:ℤ) → d%4 = (if r=3 then 0 else 2) → d ∈ offsets)
    (hcovers : ∀ i : Fin 47, ∀ d ∈ offsets, ∀ c : ℤ, |c| < 4096 → c%8=4 →
        bandValue (-46+2*(i.val:ℤ)) d first.uLower ≤ (c:ℝ) →
        (c:ℝ) ≤ bandValue (-46+2*(i.val:ℤ)) d last.uUpper →
        Nonempty (MiddleCrossing r (-46+2*(i.val:ℤ)) d c))
    {n : ℕ} (hn : 11 ≤ n) (hn' : n%8=r) (hpn : p ≤ n) (hnq : n ≤ q)
    (hann1 : 64*D*n < (n+1)^2)
    (hann2 : 16*(n:ℝ)*((n:ℝ)+1) ≤ (1+1/(D:ℝ))^(n+1-n/2))
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  have ho := odd_of_residue hr hn'
  obtain ⟨a,b,c,ha,hb,hc,hab,hbb,hcb,_,h3,h5,hoff,u,hu,hu16,hroot,hval⟩ :=
    cubic_candidate_with_geometry hn ho hg hd hdiv
  let d := b-16*a
  have hOff := hoff hD hann1 hann2
  have hOff' : |d| < (B:ℤ) := by
    dsimp [d]
    exact_mod_cast hOff.trans hnum
  have hR : d % 4 = (if r=3 then 0 else 2) := by
    dsimp [d]
    rcases hr with hr3 | hr5
    · have hb := h3 (hn'.trans hr3)
      simp [hr3]
      omega
    · have hb := h5 (hn'.trans hr5)
      simp [hr5]
      omega
  have hmem := hOffset d hOff' hR
  have ha' := abs_lt.mp hab
  have hA : a ≤ 46 := by omega
  have hB : -6 ≤ d := by have := (abs_lt.mp hOff').1; omega
  have hmon := (bandValue_strict hA hB).monotoneOn
  have hLo := first.lower_of_later (odd_of_residue hr hp) ho hpn hu hroot
  have hHi := last.upper_of_earlier ho (odd_of_residue hr hq) hnq hu hroot
  have hU : u ∈ Set.Icc (159/10:ℝ) 16 := ⟨hfirst.1.trans hLo,hu16.le⟩
  have hVal : (c:ℝ) = bandValue a d u := by
    dsimp [bandValue,crossingValue,d]
    push_cast
    linarith only [hval]
  let i : ℕ := ((a+46)/2).toNat
  have hi : i < 47 := by dsimp [i]; omega
  have hai : -46+2*(i:ℤ) = a := by dsimp [i]; omega
  have hcase := hcovers ⟨i,hi⟩ d hmem c hcb hc
  change (bandValue (-46+2*(i:ℤ)) d first.uLower ≤ (c:ℝ)) →
      ((c:ℝ) ≤ bandValue (-46+2*(i:ℤ)) d last.uUpper) →
      Nonempty (MiddleCrossing r (-46+2*(i:ℤ)) d c) at hcase
  rw [hai,hVal] at hcase
  obtain ⟨w⟩ := hcase (hmon hfirst hU hLo) (hmon hU hlast hHi)
  have hres := w.before_residue
  have hw2 : (w.before+8)%8=r := by omega
  by_cases hk : n ≤ w.before
  · have hu' := w.left.upper_of_earlier ho (odd_of_residue hr w.before_residue) hk hu hroot
    have hv := hmon hU w.leftMem hu'
    rw [← hVal] at hv
    exact (not_lt_of_ge hv) w.before_val
  · have hw : w.before+8 ≤ n := by omega
    have hu' := w.right.lower_of_later (odd_of_residue hr hw2) ho hw hu hroot
    have hv := hmon w.rightMem hU hu'
    rw [← hVal] at hv
    exact (not_lt_of_ge hv) w.after_val

end OMA.A115257Cubic

/- Integer checks for root brackets stored with a fixed dyadic denominator. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

private structure PackedBracket where
  degree : ℕ
  lower : ℕ
  width : ℕ
  depth : ℕ

private def PackedBracket.upper (b : PackedBracket) : ℕ := b.lower+b.width

private def PackedBracket.OK (b : PackedBracket) : Bool :=
  let m := b.degree+1
  let I := approxCoeff m anchor128
  decide (127 ≤ b.degree ∧ Even m ∧ b.depth ≤ 100 ∧ 0 < b.lower) &&
  certifiedSignFrom (2^160) (b.lower*2^97:ℕ) m b.depth 100 base100 I true &&
  certifiedSignFrom (2^160) (b.upper*2^97:ℕ) m b.depth 100 base100 I false

private noncomputable def PackedBracket.toBracket (b : PackedBracket) (h : b.OK = true) :
    RootBracket b.degree := by
  simp only [PackedBracket.OK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn := h.1.1.1
  have hm := h.1.1.2.1
  have hk := h.1.1.2.2.1
  have hl := h.1.1.2.2.2
  exact checkedRootBracket b.degree b.depth (b.lower*2^97) (b.upper*2^97)
    (approxCoeff (b.degree+1) anchor128) hn hm hk (by positivity)
    (Nat.mul_le_mul_right _ (by simp [PackedBracket.upper])) rfl h.1.2 h.2

private def reciprocalNumerator : ℕ := 16*2^63

lemma PackedBracket.uLower (b : PackedBracket) (h : b.OK = true) :
    (b.toBracket h).uLower = (reciprocalNumerator:ℝ)/(b.upper:ℝ) := by
  change 16 / ((((b.upper*2^97:ℕ):ℝ))/((2^160:ℤ):ℝ)) =
    (reciprocalNumerator:ℝ)/(b.upper:ℝ)
  push_cast
  rw [div_div_eq_mul_div,mul_comm (b.upper:ℝ),← div_div]
  norm_num [reciprocalNumerator]

lemma PackedBracket.uUpper (b : PackedBracket) (h : b.OK = true) :
    (b.toBracket h).uUpper = (reciprocalNumerator:ℝ)/(b.lower:ℝ) := by
  change 16 / ((((b.lower*2^97:ℕ):ℝ))/((2^160:ℤ):ℝ)) =
    (reciprocalNumerator:ℝ)/(b.lower:ℝ)
  push_cast
  rw [div_div_eq_mul_div,mul_comm (b.lower:ℝ),← div_div]
  norm_num [reciprocalNumerator]

lemma PackedBracket.lower_pos (b : PackedBracket) (h : b.OK = true) : 0 < b.lower := by
  simp only [PackedBracket.OK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2.2.2

lemma PackedBracket.upper_pos (b : PackedBracket) (h : b.OK = true) : 0 < b.upper :=
  (b.lower_pos h).trans_le (by simp [PackedBracket.upper])

private def bandNumerator (a d : ℤ) (t : ℕ) : ℤ :=
  let p := (reciprocalNumerator:ℤ)
  let q := (t:ℤ)
  p^3+a*p*(16*q-p)*q+d*p*q^2

lemma bandValue_div {a d : ℤ} {t : ℕ} (ht : 0 < t) :
    bandValue a d ((reciprocalNumerator:ℝ)/(t:ℝ)) = (bandNumerator a d t:ℝ)/(t:ℝ)^3 := by
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  unfold bandValue bandNumerator crossingValue
  push_cast
  field_simp

lemma bandValue_lt_integer {a d c : ℤ} {t : ℕ} (ht : 0 < t)
    (hc : bandNumerator a d t < c*(t:ℤ)^3) :
    bandValue a d ((reciprocalNumerator:ℝ)/(t:ℝ)) < (c:ℝ) := by
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  rw [bandValue_div ht,div_lt_iff₀ (by positivity)]
  exact_mod_cast hc

lemma integer_lt_bandValue {a d c : ℤ} {t : ℕ} (ht : 0 < t)
    (hc : c*(t:ℤ)^3 < bandNumerator a d t) :
    (c:ℝ) < bandValue a d ((reciprocalNumerator:ℝ)/(t:ℝ)) := by
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  rw [bandValue_div ht,lt_div_iff₀ (by positivity)]
  exact_mod_cast hc

private def nearBoundary (t : ℕ) : Prop :=
  159*t ≤ 10*reciprocalNumerator ∧ reciprocalNumerator ≤ 16*t

private instance (t : ℕ) : Decidable (nearBoundary t) := by unfold nearBoundary; infer_instance

lemma nearBoundary_sound {t : ℕ} (ht : 0 < t) (h : nearBoundary t) :
    (reciprocalNumerator:ℝ)/(t:ℝ) ∈ Set.Icc (159/10:ℝ) 16 := by
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  have h1 : 159*(t:ℝ) ≤ 10*(reciprocalNumerator:ℝ) := by exact_mod_cast h.1
  have h2 : (reciprocalNumerator:ℝ) ≤ 16*(t:ℝ) := by exact_mod_cast h.2
  exact ⟨(le_div_iff₀ htr).mpr (by linarith), (div_le_iff₀ htr).mpr h2⟩

end OMA.A115257Cubic

/- Integer validation of all crossings listed for a degree band. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257

private lemma RootBracket.uLower_cast {i j : ℕ} (he : i = j) (b : RootBracket i) :
    (he ▸ b).uLower = b.uLower := by cases he; rfl

private def bracketAt (bs : List PackedBracket) (i : ℕ) : PackedBracket :=
  bs[i]?.getD ⟨0,0,0,0⟩

lemma bracketAt_mem {bs : List PackedBracket} {i : ℕ} (hi : i < bs.length) :
    bracketAt bs i ∈ bs := by
  simp only [bracketAt,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi

private def crossOK (bs : List PackedBracket) (r : ℕ) (a d c : ℤ) (xy : ℕ×ℕ) : Bool :=
  let x := bracketAt bs xy.1
  let y := bracketAt bs xy.2
  decide (xy.1 < bs.length ∧ xy.2 < bs.length ∧ x.degree%8=r ∧ y.degree=x.degree+8 ∧
    nearBoundary x.lower ∧ nearBoundary y.upper ∧
    bandNumerator a d x.lower < c*(x.lower:ℤ)^3 ∧
    c*(y.upper:ℤ)^3 < bandNumerator a d y.upper)

lemma crossOK_sound {bs : List PackedBracket} (hbs : ∀ b ∈ bs, b.OK = true)
    {r : ℕ} {a d c : ℤ} {xy : ℕ×ℕ} (h : crossOK bs r a d c xy = true) :
    Nonempty (MiddleCrossing r a d c) := by
  simp only [crossOK,decide_eq_true_eq] at h
  let x := bracketAt bs xy.1
  let y := bracketAt bs xy.2
  obtain ⟨hx,hy,hres,hdeg,hxNear,hyNear,hxVal,hyVal⟩ := h
  have hxOK := hbs x (bracketAt_mem hx)
  have hyOK := hbs y (bracketAt_mem hy)
  let right : RootBracket (x.degree+8) := hdeg ▸ y.toBracket hyOK
  have hleft : (x.toBracket hxOK).uUpper = (reciprocalNumerator:ℝ)/(x.lower:ℝ) := x.uUpper hxOK
  have hright : right.uLower = (reciprocalNumerator:ℝ)/(y.upper:ℝ) :=
    (RootBracket.uLower_cast hdeg (y.toBracket hyOK)).trans (y.uLower hyOK)
  refine ⟨⟨x.degree,hres,x.toBracket hxOK,right,?_,?_,?_,?_⟩⟩
  · rw [hleft]; exact nearBoundary_sound (x.lower_pos hxOK) hxNear
  · rw [hright]; exact nearBoundary_sound (y.upper_pos hyOK) hyNear
  · rw [hleft]; exact bandValue_lt_integer (x.lower_pos hxOK) hxVal
  · rw [hright]; exact integer_lt_bandValue (y.upper_pos hyOK) hyVal

private structure CrossingGroup where
  firstMultiple : ℤ
  lastMultiple : ℤ
  pairs : List (ℕ×ℕ)

private def CrossingGroup.low (g : CrossingGroup) : ℤ := max (-512) g.firstMultiple
private def CrossingGroup.high (g : CrossingGroup) : ℤ := min 511 g.lastMultiple

private def CrossingGroup.OK (bs : List PackedBracket) (r : ℕ) (a d : ℤ)
    (p q : PackedBracket) (g : CrossingGroup) : Bool :=
  decide (((8*(g.firstMultiple-1)+4)*(p.upper:ℤ)^3 < bandNumerator a d p.upper) ∧
    (bandNumerator a d q.lower < (8*(g.lastMultiple+1)+4)*(q.lower:ℤ)^3) ∧
    g.pairs.length = (g.high-g.low+1).toNat) &&
  (List.range g.pairs.length).all (fun i =>
    crossOK bs r a d (8*(g.low+(i:ℤ))+4) (g.pairs[i]?.getD (0,0)))

lemma CrossingGroup.sound {bs : List PackedBracket} (hbs : ∀ b ∈ bs, b.OK=true)
    {r : ℕ} {a d : ℤ} {p q : PackedBracket} (hp : p.OK=true) (hq : q.OK=true)
    {g : CrossingGroup} (h : g.OK bs r a d p q=true)
    {c : ℤ} (hc : c%8=4) (hcabs : |c| < 4096)
    (h0 : bandValue a d (p.toBracket hp).uLower ≤ (c:ℝ))
    (h1 : (c:ℝ) ≤ bandValue a d (q.toBracket hq).uUpper) :
    Nonempty (MiddleCrossing r a d c) := by
  simp only [CrossingGroup.OK,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [p.uLower hp] at h0
  rw [q.uUpper hq] at h1
  have hlo := integer_lt_bandValue (p.upper_pos hp) h.1.1
  have hhi := bandValue_lt_integer (q.lower_pos hq) h.1.2.1
  have hl : 8*(g.firstMultiple-1)+4 < c := by exact_mod_cast hlo.trans_le h0
  have hu : c < 8*(g.lastMultiple+1)+4 := by exact_mod_cast h1.trans_lt hhi
  have hc' := abs_lt.mp hcabs
  let k := (c-4)/8
  have hk : 8*k+4 = c := by dsimp [k]; omega
  have hkl : g.low ≤ k := by unfold CrossingGroup.low; omega
  have hku : k ≤ g.high := by unfold CrossingGroup.high; omega
  let i := (k-g.low).toNat
  have hib : (i:ℤ) = k-g.low := Int.toNat_of_nonneg (by omega)
  have heil : (((g.high-g.low+1).toNat:ℕ):ℤ)=g.high-g.low+1 :=
    Int.toNat_of_nonneg (by omega)
  have hi : i < g.pairs.length := by have he := h.1.2.2; omega
  have hcross := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  have he : 8*(g.low+(i:ℤ))+4 = c := by omega
  rw [he] at hcross
  exact crossOK_sound hbs hcross

private def groupAt (gs : List CrossingGroup) (offsets : List ℤ) (i : ℕ) (d : ℤ) : CrossingGroup :=
  gs[i*offsets.length+offsets.idxOf d]?.getD ⟨0,-1,[]⟩

private def checkGroups (bs : List PackedBracket) (r : ℕ) (offsets : List ℤ)
    (p q : PackedBracket) (gs : List CrossingGroup) : Bool :=
  (List.range 47).all fun i => offsets.all fun d =>
    (groupAt gs offsets i d).OK bs r (-46+2*(i:ℤ)) d p q

lemma checkedGroups_sound {bs : List PackedBracket} (hbs : ∀ b ∈ bs, b.OK=true)
    {r : ℕ} {offsets : List ℤ} {p q : PackedBracket} (hp : p.OK=true) (hq : q.OK=true)
    {gs : List CrossingGroup} (h : checkGroups bs r offsets p q gs=true)
    (i : Fin 47) (d : ℤ) (hd : d∈offsets) (c : ℤ) (hcabs : |c|<4096) (hc : c%8=4)
    (h0 : bandValue (-46+2*(i.val:ℤ)) d (p.toBracket hp).uLower ≤ (c:ℝ))
    (h1 : (c:ℝ) ≤ bandValue (-46+2*(i.val:ℤ)) d (q.toBracket hq).uUpper) :
    Nonempty (MiddleCrossing r (-46+2*(i.val:ℤ)) d c) := by
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)) d hd
  exact CrossingGroup.sound hbs hp hq h' hc hcabs h0 h1

end OMA.A115257Cubic

/- Packed dyadic endpoints for the middle windows. -/

namespace OMA.A115257Cubic

private def middlePacked0 : List PackedBracket := [
  ⟨8195, 9245639798357367498, 70, 5⟩,
  ⟨8197, 9245634909404172892, 70, 5⟩,
  ⟨8219, 9245581279291878576, 70, 5⟩,
  ⟨8227, 9245561844622886774, 70, 5⟩,
  ⟨8235, 9245542445629614012, 70, 5⟩,
  ⟨8237, 9245537601443917164, 72, 5⟩,
  ⟨8243, 9245523082212207580, 70, 5⟩,
  ⟨8245, 9245518246904919388, 70, 5⟩,
  ⟨8251, 9245503754271190406, 70, 5⟩,
  ⟨8259, 9245484461707459280, 70, 5⟩,
  ⟨8261, 9245479644082649242, 70, 5⟩,
  ⟨8269, 9245460395601728500, 70, 5⟩,
  ⟨8277, 9245441182276469414, 70, 5⟩,
  ⟨8291, 9245407643256317898, 70, 5⟩,
  ⟨8299, 9245388526105431254, 70, 5⟩,
  ⟨8307, 9245369443744964478, 70, 5⟩,
  ⟨8315, 9245350396078382574, 70, 5⟩,
  ⟨8323, 9245331383009510570, 70, 5⟩,
  ⟨8331, 9245312404442531836, 70, 5⟩,
  ⟨8333, 9245307665180513448, 70, 5⟩,
  ⟨8341, 9245288729606702362, 70, 5⟩,
  ⟨8347, 9245274550432769310, 70, 5⟩,
  ⟨8355, 9245255674800128918, 70, 5⟩,
  ⟨8365, 9245232128232610362, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked0OK : middlePacked0.all PackedBracket.OK = true := by decide +kernel

private def middlePacked24 : List PackedBracket := [
  ⟨8373, 9245213329242650898, 70, 5⟩,
  ⟨8379, 9245199252259417188, 70, 5⟩,
  ⟨8387, 9245180512552576582, 70, 5⟩,
  ⟨8405, 9245138471462396096, 72, 5⟩,
  ⟨8413, 9245119841098465775, 70, 5⟩,
  ⟨8419, 9245105890280876226, 70, 5⟩,
  ⟨8427, 9245087318391095007, 70, 5⟩,
  ⟨8437, 9245064150329641512, 70, 5⟩,
  ⟨8445, 9245045653210276344, 72, 5⟩,
  ⟨8475, 9244976582930915690, 70, 5⟩,
  ⟨8483, 9244958242159321942, 70, 5⟩,
  ⟨8493, 9244935362110163334, 70, 5⟩,
  ⟨8501, 9244917094695092568, 72, 5⟩,
  ⟨8507, 9244903415439991500, 70, 5⟩,
  ⟨8515, 9244885204770893018, 70, 5⟩,
  ⟨8525, 9244862486853986988, 72, 5⟩,
  ⟨8533, 9244844348749590667, 70, 5⟩,
  ⟨8539, 9244830766247843462, 70, 5⟩,
  ⟨8547, 9244812684278035106, 70, 5⟩,
  ⟨8549, 9244808168782383102, 70, 5⟩,
  ⟨8557, 9244790126746552936, 70, 5⟩,
  ⟨8563, 9244776616126171982, 70, 5⟩,
  ⟨8571, 9244758629772194344, 70, 5⟩,
  ⟨8573, 9244754138140242020, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked24OK : middlePacked24.all PackedBracket.OK = true := by decide +kernel

private def middlePacked48 : List PackedBracket := [
  ⟨8581, 9244736191398615958, 70, 5⟩,
  ⟨8589, 9244718276251094768, 70, 5⟩,
  ⟨8611, 9244669171811281715, 70, 5⟩,
  ⟨8619, 9244651374388882854, 70, 5⟩,
  ⟨8643, 9244598168952609250, 70, 5⟩,
  ⟨8651, 9244580495807286968, 70, 5⟩,
  ⟨8669, 9244540843945659636, 70, 5⟩,
  ⟨8677, 9244523270803015987, 70, 5⟩,
  ⟨8691, 9244492591377051451, 70, 5⟩,
  ⟨8699, 9244475102179182442, 70, 5⟩,
  ⟨8707, 9244457643355031322, 70, 5⟩,
  ⟨8717, 9244435862415385924, 70, 5⟩,
  ⟨8725, 9244418471638477072, 70, 5⟩,
  ⟨8731, 9244405448322051476, 70, 5⟩,
  ⟨8739, 9244388110191364164, 70, 5⟩,
  ⟨8747, 9244370802035112484, 70, 5⟩,
  ⟨8749, 9244366479670290231, 70, 5⟩,
  ⟨8755, 9244353523774288519, 70, 5⟩,
  ⟨8757, 9244349208871011036, 72, 5⟩,
  ⟨8763, 9244336275330164260, 72, 5⟩,
  ⟨8765, 9244331967868793138, 70, 5⟩,
  ⟨8771, 9244319056624290366, 70, 5⟩,
  ⟨8773, 9244314756585256660, 70, 5⟩,
  ⟨8781, 9244297574942298844, 72, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked48OK : middlePacked48.all PackedBracket.OK = true := by decide +kernel

private def middlePacked72 : List PackedBracket := [
  ⟨8787, 9244284708114882164, 72, 5⟩,
  ⟨8789, 9244280422862092820, 70, 5⟩,
  ⟨8795, 9244267578155831368, 70, 5⟩,
  ⟨8797, 9244263300267086372, 70, 5⟩,
  ⟨8805, 9244246207080000734, 70, 5⟩,
  ⟨8971, 9243898030006084256, 70, 5⟩,
  ⟨8979, 9243881557843247479, 70, 5⟩,
  ⟨8987, 9243865113401489884, 70, 5⟩,
  ⟨8989, 9243861006614128583, 70, 5⟩,
  ⟨8995, 9243848696609685060, 70, 5⟩,
  ⟨8997, 9243844596723727218, 70, 5⟩,
  ⟨9003, 9243832307396951884, 72, 5⟩,
  ⟨9005, 9243828214394715424, 70, 5⟩,
  ⟨9011, 9243815945692653462, 70, 5⟩,
  ⟨9013, 9243811859556517194, 70, 5⟩,
  ⟨9019, 9243799611426396064, 70, 5⟩,
  ⟨9021, 9243795532138799428, 70, 5⟩,
  ⟨9027, 9243783304528028082, 70, 5⟩,
  ⟨9029, 9243779232071470884, 70, 5⟩,
  ⟨9037, 9243762959284681128, 70, 5⟩,
  ⟨9043, 9243750772555558242, 70, 5⟩,
  ⟨9045, 9243746713708819499, 70, 5⟩,
  ⟨9051, 9243734547342354368, 70, 5⟩,
  ⟨9059, 9243718349218833816, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked72OK : middlePacked72.all PackedBracket.OK = true := by decide +kernel

private def middlePacked96 : List PackedBracket := [
  ⟨9069, 9243698139554271704, 70, 5⟩,
  ⟨9077, 9243682002130775376, 72, 5⟩,
  ⟨9099, 9243637762541235994, 70, 5⟩,
  ⟨9107, 9243621725515948766, 70, 5⟩,
  ⟨9115, 9243605715102567778, 70, 5⟩,
  ⟨9141, 9243553864235411128, 72, 5⟩,
  ⟨9149, 9243537966174283660, 70, 5⟩,
  ⟨9179, 9243478581792828108, 72, 5⟩,
  ⟨9187, 9243462807884191252, 70, 5⟩,
  ⟨9195, 9243447059924384228, 70, 5⟩,
  ⟨9203, 9243431337848326782, 70, 5⟩,
  ⟨9205, 9243427411366042602, 70, 5⟩,
  ⟨9213, 9243411721553487154, 70, 5⟩,
  ⟨9219, 9243399971088235608, 70, 5⟩,
  ⟨9227, 9243384326275134584, 70, 5⟩,
  ⟨9237, 9243364806287272932, 70, 5⟩,
  ⟨9245, 9243349219041837118, 70, 5⟩,
  ⟨9251, 9243337545333754874, 70, 5⟩,
  ⟨9259, 9243322002640009238, 70, 5⟩,
  ⟨9261, 9243318120933250300, 72, 5⟩,
  ⟨9269, 9243302609943290910, 70, 5⟩,
  ⟨9283, 9243275526531995956, 72, 5⟩,
  ⟨9291, 9243260084943973046, 70, 5⟩,
  ⟨9293, 9243256228474347608, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked96OK : middlePacked96.all PackedBracket.OK = true := by decide +kernel

private def middlePacked120 : List PackedBracket := [
  ⟨9301, 9243240818276127592, 70, 5⟩,
  ⟨9309, 9243225433119702091, 70, 5⟩,
  ⟨9317, 9243210072943031192, 72, 5⟩,
  ⟨9323, 9243198569166287624, 72, 5⟩,
  ⟨9331, 9243183252555524630, 70, 5⟩,
  ⟨9349, 9243148880800307800, 70, 5⟩,
  ⟨9357, 9243133644599011611, 70, 5⟩,
  ⟨9363, 9243122233602866690, 70, 5⟩,
  ⟨9371, 9243107040432473898, 70, 5⟩,
  ⟨9389, 9243072945306944752, 70, 5⟩,
  ⟨9397, 9243057831560649488, 70, 5⟩,
  ⟨9451, 9242956446674430463, 70, 5⟩,
  ⟨9459, 9242941519786990368, 72, 5⟩,
  ⟨9477, 9242908021417300058, 70, 5⟩,
  ⟨9485, 9242893171842614368, 72, 5⟩,
  ⟨9499, 9242867241997789470, 70, 5⟩,
  ⟨9507, 9242852457365397622, 70, 5⟩,
  ⟨9515, 9242837696240984044, 70, 5⟩,
  ⟨9525, 9242819277806766140, 72, 5⟩,
  ⟨9533, 9242804569367235094, 70, 5⟩,
  ⟨9539, 9242793553346690640, 70, 5⟩,
  ⟨9547, 9242778885686193134, 70, 5⟩,
  ⟨9557, 9242760583764016232, 70, 5⟩,
  ⟨9565, 9242745968280730158, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked120OK : middlePacked120.all PackedBracket.OK = true := by decide +kernel

private def middlePacked144 : List PackedBracket := [
  ⟨9643, 9242604669397356316, 70, 5⟩,
  ⟨9651, 9242590299339079816, 72, 5⟩,
  ⟨9661, 9242572368414683840, 70, 5⟩,
  ⟨9669, 9242558048928437640, 70, 5⟩,
  ⟨9675, 9242547324009677302, 70, 5⟩,
  ⟨9683, 9242533043669739038, 70, 5⟩,
  ⟨9691, 9242518785625854800, 70, 5⟩,
  ⟨9701, 9242500994343992458, 70, 5⟩,
  ⟨9709, 9242486786272450306, 70, 5⟩,
  ⟨9717, 9242472600325103636, 72, 5⟩,
  ⟨9747, 9242419599171584895, 70, 5⟩,
  ⟨9755, 9242405517599780588, 70, 5⟩,
  ⟨9763, 9242391457852453498, 70, 5⟩,
  ⟨9771, 9242377419878037163, 70, 5⟩,
  ⟨9781, 9242359902949879226, 70, 5⟩,
  ⟨9789, 9242345913776819382, 70, 5⟩,
  ⟨9795, 9242335436079040554, 70, 5⟩,
  ⟨9803, 9242321484683868060, 70, 5⟩,
  ⟨9813, 9242304075692985086, 70, 5⟩,
  ⟨9821, 9242290172641108224, 70, 5⟩,
  ⟨9859, 9242224424586186304, 72, 5⟩,
  ⟨9867, 9242210643923476724, 72, 5⟩,
  ⟨9885, 9242179714567055898, 70, 5⟩,
  ⟨9893, 9242166002355158711, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked144OK : middlePacked144.all PackedBracket.OK = true := by decide +kernel

private def middlePacked168 : List PackedBracket := [
  ⟨9907, 9242142056383823382, 70, 5⟩,
  ⟨9915, 9242128401687507795, 70, 5⟩,
  ⟨9963, 9242046909114678551, 70, 5⟩,
  ⟨9971, 9242033399171720607, 70, 5⟩,
  ⟨9981, 9242016540548447227, 70, 5⟩,
  ⟨9989, 9242003076636463798, 70, 5⟩,
  ⟨10003, 9241979563805036688, 70, 5⟩,
  ⟨10011, 9241966155828927655, 70, 5⟩,
  ⟨10021, 9241949424333325736, 70, 5⟩,
  ⟨10027, 9241939400587413386, 70, 5⟩,
  ⟨10029, 9241936061859657208, 70, 5⟩,
  ⟨10035, 9241926053228882330, 70, 5⟩,
  ⟨10045, 9241909397309169858, 70, 5⟩,
  ⟨10053, 9241896095139871886, 70, 5⟩,
  ⟨10059, 9241886131646457826, 70, 5⟩,
  ⟨10067, 9241872864463168340, 70, 5⟩,
  ⟨10077, 9241856308503878826, 70, 5⟩,
  ⟨10085, 9241843086096707112, 70, 5⟩,
  ⟨10141, 9241751081861014348, 72, 5⟩,
  ⟨10149, 9241738016804832514, 70, 5⟩,
  ⟨10203, 9241650334672003451, 70, 5⟩,
  ⟨10211, 9241637419341538028, 70, 5⟩,
  ⟨10251, 9241573128756568436, 72, 5⟩,
  ⟨10259, 9241560327552550559, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked168OK : middlePacked168.all PackedBracket.OK = true := by decide +kernel

private def middlePacked192 : List PackedBracket := [
  ⟨10261, 9241557130201866327, 70, 5⟩,
  ⟨10267, 9241547545219965608, 70, 5⟩,
  ⟨10269, 9241544352580508000, 70, 5⟩,
  ⟨10275, 9241534781716403370, 70, 5⟩,
  ⟨10283, 9241522036999581734, 70, 5⟩,
  ⟨10285, 9241518853750861768, 70, 5⟩,
  ⟨10291, 9241509311027346208, 70, 5⟩,
  ⟨10293, 9241506132458201036, 72, 5⟩,
  ⟨10299, 9241496603757669426, 70, 5⟩,
  ⟨10301, 9241493429857612019, 70, 5⟩,
  ⟨10309, 9241480745907225591, 70, 5⟩,
  ⟨10323, 9241458593745614828, 70, 5⟩,
  ⟨10331, 9241445960868425254, 70, 5⟩,
  ⟨10333, 9241442805540478543, 70, 5⟩,
  ⟨10341, 9241430195774725152, 70, 5⟩,
  ⟨10349, 9241417604451710022, 70, 5⟩,
  ⟨10547, 9241111731308613472, 70, 5⟩,
  ⟨10555, 9241099601066613120, 72, 5⟩,
  ⟨10565, 9241084462705821088, 70, 5⟩,
  ⟨10573, 9241072371524286020, 72, 5⟩,
  ⟨10579, 9241063314492435072, 70, 5⟩,
  ⟨10587, 9241051253558762778, 70, 5⟩,
  ⟨10597, 9241036201620747560, 72, 5⟩,
  ⟨10603, 9241027183351966516, 72, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked192OK : middlePacked192.all PackedBracket.OK = true := by decide +kernel

private def middlePacked216 : List PackedBracket := [
  ⟨10605, 9241024179407867723, 70, 5⟩,
  ⟨10611, 9241015174003884466, 70, 5⟩,
  ⟨10621, 9241000186390012066, 70, 5⟩,
  ⟨10629, 9240988215510570576, 70, 5⟩,
  ⟨10643, 9240967307444257583, 70, 5⟩,
  ⟨10651, 9240955383327311668, 72, 5⟩,
  ⟨10661, 9240940501992343750, 70, 5⟩,
  ⟨10669, 9240928615928670376, 70, 5⟩,
  ⟨10683, 9240907855848163128, 70, 5⟩,
  ⟨10691, 9240896016043002442, 70, 5⟩,
  ⟨10709, 9240869437680268162, 70, 5⟩,
  ⟨10717, 9240857652191070816, 70, 5⟩,
  ⟨10731, 9240837067594166554, 70, 5⟩,
  ⟨10739, 9240825327768298882, 70, 5⟩,
  ⟨10811, 9240720409303174100, 70, 5⟩,
  ⟨10819, 9240708833270945664, 70, 5⟩,
  ⟨10827, 9240697273426102060, 72, 5⟩,
  ⟨10829, 9240694385990124290, 70, 5⟩,
  ⟨10835, 9240685729734138112, 70, 5⟩,
  ⟨10837, 9240682846331000414, 70, 5⟩,
  ⟨10843, 9240674202160647498, 70, 5⟩,
  ⟨10851, 9240662690671322396, 70, 5⟩,
  ⟨10861, 9240648323875916792, 70, 5⟩,
  ⟨10869, 9240636848451033932, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked216OK : middlePacked216.all PackedBracket.OK = true := by decide +kernel

private def middlePacked240 : List PackedBracket := [
  ⟨10899, 9240593957593931964, 70, 5⟩,
  ⟨10907, 9240582557741346666, 70, 5⟩,
  ⟨10923, 9240559805442359538, 70, 5⟩,
  ⟨10931, 9240548452929178618, 70, 5⟩,
  ⟨10941, 9240534284380475240, 70, 5⟩,
  ⟨10949, 9240522967175339882, 70, 5⟩,
  ⟨10963, 9240503199677198912, 70, 5⟩,
  ⟨10971, 9240491925399328642, 70, 5⟩,
  ⟨10981, 9240477854413028740, 70, 5⟩,
  ⟨10989, 9240466615072996888, 70, 5⟩,
  ⟨11075, 9240346762881074167, 70, 5⟩,
  ⟨11083, 9240335703338979378, 70, 5⟩,
  ⟨11091, 9240324658895915846, 70, 5⟩,
  ⟨11093, 9240321900140689328, 70, 5⟩,
  ⟨11099, 9240313629520460978, 70, 5⟩,
  ⟨11101, 9240310874527237154, 70, 5⟩,
  ⟨11107, 9240302615181280076, 72, 5⟩,
  ⟨11115, 9240291615847126026, 70, 5⟩,
  ⟨11117, 9240288868354469503, 70, 5⟩,
  ⟨11125, 9240277887732790692, 70, 5⟩,
  ⟨11133, 9240266922046151358, 70, 5⟩,
  ⟨11147, 9240247767938884276, 72, 5⟩,
  ⟨11155, 9240236843164201730, 70, 5⟩,
  ⟨11163, 9240225933208885470, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked240OK : middlePacked240.all PackedBracket.OK = true := by decide +kernel

private def middlePacked264 : List PackedBracket := [
  ⟨11171, 9240215038042292932, 70, 5⟩,
  ⟨11221, 9240147276411160864, 70, 5⟩,
  ⟨11229, 9240136487554221110, 70, 5⟩,
  ⟨11243, 9240117642021424094, 70, 5⟩,
  ⟨11251, 9240106893075316692, 70, 5⟩,
  ⟨11261, 9240093477219660570, 70, 5⟩,
  ⟨11269, 9240082760760606888, 72, 5⟩,
  ⟨11283, 9240064041567008068, 70, 5⟩,
  ⟨11291, 9240053364611372492, 70, 5⟩,
  ⟨11301, 9240040038536592104, 70, 5⟩,
  ⟨11309, 9240029393736961832, 72, 5⟩,
  ⟨11403, 9239905376571205836, 70, 5⟩,
  ⟨11411, 9239894911229483350, 70, 5⟩,
  ⟨11437, 9239860994579749832, 70, 5⟩,
  ⟨11445, 9239850588032995480, 70, 5⟩,
  ⟨11475, 9239811685814399192, 70, 5⟩,
  ⟨11483, 9239801344385445400, 70, 5⟩,
  ⟨11507, 9239770401767965426, 70, 5⟩,
  ⟨11515, 9239760114694238728, 70, 5⟩,
  ⟨11533, 9239737018172228340, 70, 5⟩,
  ⟨11541, 9239726774941914640, 70, 5⟩,
  ⟨11555, 9239708881595749654, 70, 5⟩,
  ⟨11563, 9239698675241484374, 70, 5⟩,
  ⟨11571, 9239688482246502118, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked264OK : middlePacked264.all PackedBracket.OK = true := by decide +kernel

private def middlePacked288 : List PackedBracket := [
  ⟨11581, 9239675759748667439, 70, 5⟩,
  ⟨11589, 9239665596714727839, 70, 5⟩,
  ⟨11603, 9239647843327397694, 70, 5⟩,
  ⟨11611, 9239637716730449198, 70, 5⟩,
  ⟨11621, 9239625077044289463, 70, 5⟩,
  ⟨11629, 9239614980111427002, 70, 5⟩,
  ⟨11883, 9239301098615353091, 70, 5⟩,
  ⟨11891, 9239291418873810938, 70, 5⟩,
  ⟨11909, 9239269684473480979, 70, 5⟩,
  ⟨11917, 9239260044693108204, 70, 5⟩,
  ⟨11923, 9239252822894994414, 70, 5⟩,
  ⟨11931, 9239243204528041052, 72, 5⟩,
  ⟨11949, 9239221607786160816, 72, 5⟩,
  ⟨11957, 9239212028994977300, 72, 5⟩,
  ⟨11971, 9239195295277407998, 70, 5⟩,
  ⟨11979, 9239185749779757128, 70, 5⟩,
  ⟨11987, 9239176216345098548, 70, 5⟩,
  ⟨12021, 9239135833286637058, 70, 5⟩,
  ⟨12029, 9239126362802867452, 72, 5⟩,
  ⟨12059, 9239090954453651928, 70, 5⟩,
  ⟨12067, 9239081540380799802, 70, 5⟩,
  ⟨12131, 9239006651092379576, 70, 5⟩,
  ⟨12139, 9238997342507383174, 70, 5⟩,
  ⟨12189, 9238939426005874428, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked288OK : middlePacked288.all PackedBracket.OK = true := by decide +kernel

private def middlePacked312 : List PackedBracket := [
  ⟨12197, 9238930201091855612, 70, 5⟩,
  ⟨12211, 9238914085032660718, 70, 5⟩,
  ⟨12219, 9238904891556113714, 70, 5⟩,
  ⟨12229, 9238893415726933864, 70, 5⟩,
  ⟨12237, 9238884247850582024, 72, 5⟩,
  ⟨12251, 9238868231348140183, 70, 5⟩,
  ⟨12259, 9238859094613542396, 70, 5⟩,
  ⟨12269, 9238847689561330544, 70, 5⟩,
  ⟨12277, 9238838578186508802, 70, 5⟩,
  ⟨12283, 9238831752030544915, 70, 5⟩,
  ⟨12285, 9238829478048253050, 70, 5⟩,
  ⟨12291, 9238822660305849832, 70, 5⟩,
  ⟨12293, 9238820389125441912, 72, 5⟩,
  ⟨12365, 9238739090056402520, 72, 5⟩,
  ⟨12373, 9238730112138017940, 70, 5⟩,
  ⟨12387, 9238714427205008383, 70, 5⟩,
  ⟨12395, 9238705479450480106, 70, 5⟩,
  ⟨12557, 9238526611378309967, 70, 5⟩,
  ⟨12565, 9238517891584656356, 70, 5⟩,
  ⟨12571, 9238511358636768712, 72, 5⟩,
  ⟨12579, 9238502657220568190, 70, 5⟩,
  ⟨12597, 9238483117303671262, 70, 5⟩,
  ⟨12605, 9238474449860676004, 72, 5⟩,
  ⟨12613, 9238465792830284484, 72, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked312OK : middlePacked312.all PackedBracket.OK = true := by decide +kernel

private def middlePacked336 : List PackedBracket := [
  ⟨12643, 9238433421378658896, 72, 5⟩,
  ⟨12651, 9238424813548566792, 70, 5⟩,
  ⟨12781, 9238286367148612526, 70, 5⟩,
  ⟨12789, 9238277934453680266, 70, 5⟩,
  ⟨12803, 9238263201254816724, 72, 5⟩,
  ⟨12811, 9238254795977242812, 70, 5⟩,
  ⟨12877, 9238185829922792672, 72, 5⟩,
  ⟨12885, 9238177515876435736, 70, 5⟩,
  ⟨12899, 9238162989799365110, 70, 5⟩,
  ⟨12907, 9238154702584722072, 72, 5⟩,
  ⟨12917, 9238144357239112007, 70, 5⟩,
  ⟨12925, 9238136091879590168, 70, 5⟩,
  ⟨13045, 9238013264097488742, 70, 5⟩,
  ⟨13053, 9238005151648287584, 72, 5⟩,
  ⟨13165, 9237892558239677850, 70, 5⟩,
  ⟨13173, 9237884585260499240, 70, 5⟩,
  ⟨13189, 9237868666789276552, 72, 5⟩,
  ⟨13197, 9237860721265137986, 70, 5⟩,
  ⟨13205, 9237852784860647900, 70, 5⟩,
  ⟨13213, 9237844857559853314, 70, 5⟩,
  ⟨13227, 9237831006641380428, 70, 5⟩,
  ⟨13235, 9237823104293796736, 70, 5⟩,
  ⟨13245, 9237813239075880820, 70, 5⟩,
  ⟨13253, 9237805357055577922, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked336OK : middlePacked336.all PackedBracket.OK = true := by decide +kernel

private def middlePacked360 : List PackedBracket := [
  ⟨13533, 9237535051942602566, 70, 5⟩,
  ⟨13541, 9237527484607378186, 70, 5⟩,
  ⟨13555, 9237514262133890040, 70, 5⟩,
  ⟨13563, 9237506718046052494, 70, 5⟩,
  ⟨13573, 9237497299784481296, 70, 5⟩,
  ⟨13581, 9237489774636327206, 70, 5⟩,
  ⟨13621, 9237452274526192002, 70, 5⟩,
  ⟨13629, 9237444799530849742, 70, 5⟩,
  ⟨13643, 9237431738274620896, 70, 5⟩,
  ⟨13651, 9237424286095813436, 70, 5⟩,
  ⟨13773, 9237311656976074784, 70, 5⟩,
  ⟨13781, 9237304337479707058, 70, 5⟩,
  ⟨13811, 9237276960928424132, 70, 5⟩,
  ⟨13819, 9237269679536253930, 70, 5⟩,
  ⟨13861, 9237231582895365938, 70, 5⟩,
  ⟨13869, 9237224351181219946, 70, 5⟩,
  ⟨13875, 9237218932581037099, 70, 5⟩,
  ⟨13883, 9237211714684142008, 70, 5⟩,
  ⟨13901, 9237195503198299720, 70, 5⟩,
  ⟨13909, 9237188310855436395, 70, 5⟩,
  ⟨14037, 9237074290157063452, 70, 5⟩,
  ⟨14045, 9237067229260216010, 70, 5⟩,
  ⟨14067, 9237047851035474846, 70, 5⟩,
  ⟨14075, 9237040818640853176, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked360OK : middlePacked360.all PackedBracket.OK = true := by decide +kernel

private def middlePacked384 : List PackedBracket := [
  ⟨14149, 9236976126288822132, 70, 5⟩,
  ⟨14157, 9236969170911299200, 72, 5⟩,
  ⟨14203, 9236929321596390784, 70, 5⟩,
  ⟨14211, 9236922416237306256, 70, 5⟩,
  ⟨14365, 9236790909206205090, 70, 5⟩,
  ⟨14373, 9236784150655788388, 70, 5⟩,
  ⟨14403, 9236758869465763600, 72, 5⟩,
  ⟨14411, 9236752144662864074, 70, 5⟩,
  ⟨14461, 9236710274421337312, 70, 5⟩,
  ⟨14469, 9236703600634601375, 70, 5⟩,
  ⟨14491, 9236685283731664448, 70, 5⟩,
  ⟨14499, 9236678636101382282, 70, 5⟩,
  ⟨14885, 9236365941900390992, 70, 5⟩,
  ⟨14893, 9236359623770040302, 70, 5⟩,
  ⟨14915, 9236342282038976494, 70, 5⟩,
  ⟨14923, 9236335987971725126, 70, 5⟩,
  ⟨14957, 9236309309390905978, 70, 5⟩,
  ⟨14965, 9236303048777952923, 70, 5⟩,
  ⟨14995, 9236279627878554328, 70, 5⟩,
  ⟨15003, 9236273397300729862, 70, 5⟩,
  ⟨15133, 9236173025866015122, 70, 5⟩,
  ⟨15141, 9236166902535866452, 72, 5⟩,
  ⟨15195, 9236125729947391106, 70, 5⟩,
  ⟨15203, 9236119653886968779, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked384OK : middlePacked384.all PackedBracket.OK = true := by decide +kernel

private def middlePacked408 : List PackedBracket := [
  ⟨15309, 9236039714543576502, 70, 5⟩,
  ⟨15317, 9236033723958703282, 70, 5⟩,
  ⟨15339, 9236017280396553822, 70, 5⟩,
  ⟨15347, 9236011312000633914, 70, 5⟩,
  ⟨15557, 9235856723917575492, 70, 5⟩,
  ⟨15565, 9235850913063668980, 70, 5⟩,
  ⟨15587, 9235834962376231806, 70, 5⟩,
  ⟨15595, 9235829172705284314, 70, 5⟩,
  ⟨15733, 9235730179850012795, 70, 5⟩,
  ⟨15741, 9235724491607992100, 70, 5⟩,
  ⟨15763, 9235708877170862814, 70, 5⟩,
  ⟨15771, 9235703209434772112, 72, 5⟩,
  ⟨15997, 9235545317689641038, 70, 5⟩,
  ⟨16005, 9235539806102761748, 70, 5⟩,
  ⟨16125, 9235457754750346016, 72, 5⟩,
  ⟨16133, 9235452325819721767, 70, 5⟩,
  ⟨16149, 9235441483260643544, 70, 5⟩,
  ⟨16157, 9235436069617584790, 70, 5⟩,
  ⟨16165, 9235430661055799835, 70, 5⟩,
  ⟨16187, 9235415813651928286, 70, 5⟩,
  ⟨16195, 9235410424080309458, 70, 5⟩,
  ⟨16589, 9235151092575450408, 70, 5⟩,
  ⟨16597, 9235145947965780380, 70, 5⟩,
  ⟨16611, 9235136956207812779, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked408OK : middlePacked408.all PackedBracket.OK = true := by decide +kernel

private def middlePacked432 : List PackedBracket := [
  ⟨16619, 9235131824511418518, 70, 5⟩,
  ⟨16749, 9235049086255606152, 70, 5⟩,
  ⟨16757, 9235044034445144600, 72, 5⟩,
  ⟨16787, 9235025130831181776, 70, 5⟩,
  ⟨16795, 9235020100685559507, 70, 5⟩,
  ⟨17013, 9234884757022567996, 70, 5⟩,
  ⟨17021, 9234879852847894140, 70, 5⟩,
  ⟨17043, 9234866388886220298, 70, 5⟩,
  ⟨17051, 9234861501071175744, 70, 5⟩,
  ⟨17125, 9234816494163038422, 70, 5⟩,
  ⟨17133, 9234811650642260228, 70, 5⟩,
  ⟨17187, 9234779068761371738, 70, 5⟩,
  ⟨17195, 9234774258326464604, 70, 5⟩,
  ⟨17349, 9234682477931784900, 70, 5⟩,
  ⟨17357, 9234677752338773842, 70, 5⟩,
  ⟨17387, 9234660068107286716, 70, 5⟩,
  ⟨17395, 9234655362085192362, 70, 5⟩,
  ⟨17445, 9234626042222669466, 70, 5⟩,
  ⟨17453, 9234621365834637928, 70, 5⟩,
  ⟨17475, 9234608526712160480, 70, 5⟩,
  ⟨17483, 9234603865540612623, 70, 5⟩,
  ⟨17877, 9234379203877288662, 70, 5⟩,
  ⟨17885, 9234374739532321708, 70, 5⟩,
  ⟨17899, 9234366936039545335, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked432OK : middlePacked432.all PackedBracket.OK = true := by decide +kernel

private def middlePacked456 : List PackedBracket := [
  ⟨17907, 9234362482098644135, 70, 5⟩,
  ⟨17949, 9234339160715229627, 70, 5⟩,
  ⟨17957, 9234334730282928976, 70, 5⟩,
  ⟨17987, 9234318149465874618, 70, 5⟩,
  ⟨17995, 9234313736773857032, 70, 5⟩,
  ⟨18125, 9234242548664593782, 70, 5⟩,
  ⟨18133, 9234238199495602128, 70, 5⟩,
  ⟨18187, 9234208937573030516, 70, 5⟩,
  ⟨18195, 9234204616490549524, 70, 5⟩,
  ⟨18301, 9234147700623182026, 70, 5⟩,
  ⟨18309, 9234143430467200732, 72, 5⟩,
  ⟨18331, 9234131705774802960, 70, 5⟩,
  ⟨18339, 9234127448868518075, 70, 5⟩,
  ⟨18557, 9234012789270277999, 70, 5⟩,
  ⟨18565, 9234008630194941008, 70, 5⟩,
  ⟨18587, 9233997210256520736, 70, 5⟩,
  ⟨18595, 9233993063909544027, 70, 5⟩,
  ⟨19005, 9233785002283443884, 70, 5⟩,
  ⟨19013, 9233781027280346568, 70, 5⟩,
  ⟨19133, 9233721780893834042, 70, 5⟩,
  ⟨19141, 9233717856205739982, 70, 5⟩,
  ⟨19157, 9233710016163022290, 70, 5⟩,
  ⟨19165, 9233706100800884054, 70, 5⟩,
  ⟨19195, 9233691445781931686, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked456OK : middlePacked456.all PackedBracket.OK = true := by decide +kernel

private def middlePacked480 : List PackedBracket := [
  ⟨19203, 9233687545116965688, 70, 5⟩,
  ⟨19765, 9233421031406194934, 70, 5⟩,
  ⟨19773, 9233417341477619680, 70, 5⟩,
  ⟨19803, 9233403529451721183, 70, 5⟩,
  ⟨19811, 9233399852951430423, 70, 5⟩,
  ⟨20141, 9233250614641161742, 70, 5⟩,
  ⟨20149, 9233247054373695704, 70, 5⟩,
  ⟨20211, 9233219553034092228, 70, 5⟩,
  ⟨20219, 9233216016138094304, 72, 5⟩,
  ⟨20373, 9233148445007083888, 70, 5⟩,
  ⟨20381, 9233144961310927730, 70, 5⟩,
  ⟨20411, 9233131920542434920, 70, 5⟩,
  ⟨20419, 9233128449148679906, 70, 5⟩,
  ⟨20981, 9232890879776031595, 70, 5⟩,
  ⟨20989, 9232887585246984694, 70, 5⟩,
  ⟨21019, 9232875251972649376, 72, 5⟩,
  ⟨21027, 9232871968743447480, 70, 5⟩,
  ⟨21157, 9232818946784637236, 70, 5⟩,
  ⟨21165, 9232815704098925200, 70, 5⟩,
  ⟨21227, 9232790651988012567, 70, 5⟩,
  ⟨21235, 9232787429576855774, 70, 5⟩,
  ⟨21597, 9232643989060032276, 72, 5⟩,
  ⟨21605, 9232640870673172102, 70, 5⟩,
  ⟨21635, 9232629196229267518, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked480OK : middlePacked480.all PackedBracket.OK = true := by decide +kernel

private def middlePacked504 : List PackedBracket := [
  ⟨21643, 9232626088235378304, 70, 5⟩,
  ⟨22053, 9232469672672796550, 70, 5⟩,
  ⟨22061, 9232466675601374796, 70, 5⟩,
  ⟨22181, 9232421965976519114, 70, 5⟩,
  ⟨22189, 9232419001667454396, 70, 5⟩,
  ⟨22205, 9232413079135720868, 70, 5⟩,
  ⟨22213, 9232410120908821940, 70, 5⟩,
  ⟨22243, 9232399045559553590, 70, 5⟩,
  ⟨22251, 9232396096923933602, 70, 5⟩,
  ⟨22821, 9232191065158161824, 70, 5⟩,
  ⟨22829, 9232188256756850250, 70, 5⟩,
  ⟨22859, 9232177741883513256, 70, 5⟩,
  ⟨22867, 9232174942343768910, 70, 5⟩,
  ⟨23205, 9232058338007823912, 72, 5⟩,
  ⟨23213, 9232055617231682188, 70, 5⟩,
  ⟨23267, 9232037298488756522, 70, 5⟩,
  ⟨23275, 9232034591469223360, 72, 5⟩,
  ⟨23437, 9231980152162797290, 70, 5⟩,
  ⟨23445, 9231977482323980512, 70, 5⟩,
  ⟨23475, 9231967485826542050, 70, 5⟩,
  ⟨23483, 9231964824192295676, 70, 5⟩,
  ⟨24053, 9231779515974846540, 70, 5⟩,
  ⟨24061, 9231776974544808026, 70, 5⟩,
  ⟨24091, 9231767458466721724, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked504OK : middlePacked504.all PackedBracket.OK = true := by decide +kernel

private def middlePacked528 : List PackedBracket := [
  ⟨24099, 9231764924648096396, 70, 5⟩,
  ⟨24229, 9231723972973295198, 70, 5⟩,
  ⟨24237, 9231721466506040938, 70, 5⟩,
  ⟨24299, 9231702094563475596, 70, 5⟩,
  ⟨24307, 9231699601798491858, 70, 5⟩,
  ⟨24669, 9231588412620846818, 70, 5⟩,
  ⟨24677, 9231585990421360944, 70, 5⟩,
  ⟨24707, 9231576920449889107, 70, 5⟩,
  ⟨24715, 9231574505324896064, 70, 5⟩,
  ⟨25133, 9231450348853714274, 70, 5⟩,
  ⟨25141, 9231448010929101076, 72, 5⟩,
  ⟨25261, 9231413110970278592, 70, 5⟩,
  ⟨25269, 9231410795508540306, 70, 5⟩,
  ⟨25293, 9231403857476220911, 70, 5⟩,
  ⟨25301, 9231401547578830302, 70, 5⟩,
  ⟨25331, 9231392897814270830, 70, 5⟩,
  ⟨25339, 9231390594498124604, 70, 5⟩,
  ⟨25909, 9231229965543718656, 70, 5⟩,
  ⟨25917, 9231227758909709866, 70, 5⟩,
  ⟨25947, 9231219495551934812, 72, 5⟩,
  ⟨25955, 9231217295056540760, 70, 5⟩,
  ⟨26107, 9231175729254403926, 70, 5⟩,
  ⟨26109, 9231175185402668962, 70, 5⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem middlePacked528OK : middlePacked528.all PackedBracket.OK = true := by decide +kernel

private structure CheckedMiddleTable where
  rows : List PackedBracket
  checked : rows.all PackedBracket.OK = true

private def joinMiddleTables (x y : CheckedMiddleTable) : CheckedMiddleTable :=
  ⟨x.rows ++ y.rows, by simp only [List.all_append,x.checked,y.checked,Bool.and_true]⟩

private def middlePackedTable : CheckedMiddleTable :=
  joinMiddleTables ⟨middlePacked0,middlePacked0OK⟩ (joinMiddleTables ⟨middlePacked24,middlePacked24OK⟩ (joinMiddleTables ⟨middlePacked48,middlePacked48OK⟩ (joinMiddleTables ⟨middlePacked72,middlePacked72OK⟩ (joinMiddleTables ⟨middlePacked96,middlePacked96OK⟩ (joinMiddleTables ⟨middlePacked120,middlePacked120OK⟩ (joinMiddleTables ⟨middlePacked144,middlePacked144OK⟩ (joinMiddleTables ⟨middlePacked168,middlePacked168OK⟩ (joinMiddleTables ⟨middlePacked192,middlePacked192OK⟩ (joinMiddleTables ⟨middlePacked216,middlePacked216OK⟩ (joinMiddleTables ⟨middlePacked240,middlePacked240OK⟩ (joinMiddleTables ⟨middlePacked264,middlePacked264OK⟩ (joinMiddleTables ⟨middlePacked288,middlePacked288OK⟩ (joinMiddleTables ⟨middlePacked312,middlePacked312OK⟩ (joinMiddleTables ⟨middlePacked336,middlePacked336OK⟩ (joinMiddleTables ⟨middlePacked360,middlePacked360OK⟩ (joinMiddleTables ⟨middlePacked384,middlePacked384OK⟩ (joinMiddleTables ⟨middlePacked408,middlePacked408OK⟩ (joinMiddleTables ⟨middlePacked432,middlePacked432OK⟩ (joinMiddleTables ⟨middlePacked456,middlePacked456OK⟩ (joinMiddleTables ⟨middlePacked480,middlePacked480OK⟩ (joinMiddleTables ⟨middlePacked504,middlePacked504OK⟩ (⟨middlePacked528,middlePacked528OK⟩))))))))))))))))))))))

private def middlePackedData : List PackedBracket := middlePackedTable.rows

lemma middlePacked_sound : ∀ b ∈ middlePackedData, b.OK = true :=
  List.all_eq_true.mp middlePackedTable.checked

end OMA.A115257Cubic

/- Complete middle-range proof using compact crossing certificates. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257 OMA.A115257Cubic.ParentLemmas

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def packedBefore8195 : PackedBracket := bracketAt middlePackedData 0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def packedAfter12283 : PackedBracket := bracketAt middlePackedData 321

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma packedBefore8195OK : packedBefore8195.OK=true := middlePacked_sound _ (bracketAt_mem (by decide +kernel))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma packedAfter12283OK : packedAfter12283.OK=true := middlePacked_sound _ (bracketAt_mem (by decide +kernel))

private def groups8195 : List CrossingGroup := [
  ⟨497, 498, [(105, 106), (250, 251)]⟩,
  ⟨505, 506, [(109, 110), (256, 257)]⟩,
  ⟨513, 514, []⟩,
  ⟨497, 498, [(77, 78), (230, 231)]⟩,
  ⟨505, 506, [(83, 85), (236, 237)]⟩,
  ⟨513, 514, []⟩,
  ⟨497, 498, [(65, 67), (208, 209)]⟩,
  ⟨505, 506, [(72, 74), (212, 213)]⟩,
  ⟨513, 514, []⟩,
  ⟨497, 498, [(41, 42), (198, 200)]⟩,
  ⟨505, 506, [(45, 46), (203, 204)]⟩,
  ⟨513, 514, []⟩,
  ⟨497, 498, [(17, 18), (177, 179)]⟩,
  ⟨505, 506, [(21, 22), (182, 183)]⟩,
  ⟨513, 514, []⟩,
  ⟨498, 499, [(156, 157), (313, 314)]⟩,
  ⟨506, 507, [(160, 161), (317, 318)]⟩,
  ⟨514, 514, []⟩,
  ⟨498, 499, [(136, 137), (294, 295)]⟩,
  ⟨506, 507, [(140, 141), (298, 299)]⟩,
  ⟨514, 515, []⟩,
  ⟨498, 499, [(113, 114), (286, 287)]⟩,
  ⟨506, 507, [(117, 118), (290, 291)]⟩,
  ⟨514, 515, []⟩,
  ⟨498, 499, [(79, 81), (267, 268)]⟩,
  ⟨506, 507, [(87, 89), (271, 272)]⟩,
  ⟨514, 515, []⟩,
  ⟨498, 499, [(61, 62), (242, 243)]⟩,
  ⟨506, 507, [(67, 69), (246, 247)]⟩,
  ⟨514, 515, []⟩,
  ⟨498, 499, [(33, 34), (215, 217)]⟩,
  ⟨506, 507, [(37, 38), (220, 221)]⟩,
  ⟨514, 515, []⟩,
  ⟨498, 499, [(2, 3), (196, 198)]⟩,
  ⟨506, 507, [(8, 9), (203, 204)]⟩,
  ⟨514, 515, []⟩,
  ⟨499, 499, [(170, 171)]⟩,
  ⟨507, 507, [(174, 175)]⟩,
  ⟨515, 515, []⟩,
  ⟨499, 499, [(144, 145)]⟩,
  ⟨507, 507, [(149, 150)]⟩,
  ⟨515, 515, []⟩,
  ⟨499, 499, [(123, 124)]⟩,
  ⟨507, 507, [(127, 128)]⟩,
  ⟨515, 515, []⟩,
  ⟨499, 500, [(85, 87), (298, 299)]⟩,
  ⟨507, 508, [(94, 95), (302, 303)]⟩,
  ⟨515, 516, []⟩,
  ⟨499, 500, [(57, 58), (281, 282)]⟩,
  ⟨507, 508, [(62, 63), (285, 286)]⟩,
  ⟨515, 516, []⟩,
  ⟨499, 500, [(25, 26), (252, 254)]⟩,
  ⟨507, 508, [(29, 30), (261, 262)]⟩,
  ⟨515, 516, []⟩,
  ⟨500, 500, [(224, 225)]⟩,
  ⟨508, 508, [(228, 229)]⟩,
  ⟨516, 516, []⟩,
  ⟨500, 500, [(193, 195)]⟩,
  ⟨508, 508, [(203, 204)]⟩,
  ⟨516, 516, []⟩,
  ⟨500, 500, [(164, 165)]⟩,
  ⟨508, 508, [(168, 169)]⟩,
  ⟨516, 516, []⟩,
  ⟨500, 500, [(131, 132)]⟩,
  ⟨508, 508, [(135, 136)]⟩,
  ⟨516, 516, []⟩,
  ⟨500, 500, [(92, 94)]⟩,
  ⟨508, 508, [(98, 99)]⟩,
  ⟨516, 516, []⟩,
  ⟨500, 500, [(52, 53)]⟩,
  ⟨508, 508, [(56, 57)]⟩,
  ⟨516, 516, []⟩,
  ⟨500, 501, [(4, 6), (303, 304)]⟩,
  ⟨508, 509, [(13, 14), (307, 308)]⟩,
  ⟨516, 517, []⟩,
  ⟨501, 501, [(275, 276)]⟩,
  ⟨509, 509, [(279, 280)]⟩,
  ⟨517, 517, []⟩,
  ⟨501, 501, [(232, 234)]⟩,
  ⟨509, 509, [(240, 241)]⟩,
  ⟨517, 517, []⟩,
  ⟨501, 501, [(190, 191)]⟩,
  ⟨509, 509, [(203, 204)]⟩,
  ⟨517, 517, []⟩,
  ⟨501, 501, [(148, 149)]⟩,
  ⟨509, 509, [(154, 155)]⟩,
  ⟨517, 517, []⟩,
  ⟨501, 501, [(99, 100)]⟩,
  ⟨509, 509, [(103, 104)]⟩,
  ⟨517, 517, []⟩,
  ⟨501, 501, [(41, 42)]⟩,
  ⟨509, 509, [(50, 51)]⟩,
  ⟨517, 517, []⟩,
  ⟨502, 501, []⟩,
  ⟨510, 509, []⟩,
  ⟨518, 517, []⟩,
  ⟨502, 501, []⟩,
  ⟨510, 509, []⟩,
  ⟨518, 517, []⟩,
  ⟨502, 502, [(309, 310)]⟩,
  ⟨510, 510, [(317, 318)]⟩,
  ⟨518, 517, []⟩,
  ⟨502, 502, [(263, 264)]⟩,
  ⟨510, 510, [(271, 272)]⟩,
  ⟨518, 518, []⟩,
  ⟨502, 502, [(188, 189)]⟩,
  ⟨510, 510, [(203, 204)]⟩,
  ⟨518, 518, []⟩,
  ⟨502, 502, [(113, 114)]⟩,
  ⟨510, 510, [(127, 128)]⟩,
  ⟨518, 518, []⟩,
  ⟨502, 502, [(15, 16)]⟩,
  ⟨510, 510, [(29, 30)]⟩,
  ⟨518, 518, []⟩,
  ⟨503, 502, []⟩,
  ⟨511, 510, []⟩,
  ⟨519, 518, []⟩,
  ⟨503, 502, []⟩,
  ⟨511, 510, []⟩,
  ⟨519, 518, []⟩,
  ⟨503, 502, []⟩,
  ⟨511, 510, []⟩,
  ⟨519, 518, []⟩,
  ⟨503, 502, []⟩,
  ⟨511, 510, []⟩,
  ⟨519, 518, []⟩,
  ⟨503, 502, []⟩,
  ⟨511, 510, []⟩,
  ⟨519, 518, []⟩,
  ⟨503, 503, [(170, 171)]⟩,
  ⟨511, 511, [(203, 204)]⟩,
  ⟨519, 519, []⟩,
  ⟨504, 503, []⟩,
  ⟨512, 511, []⟩,
  ⟨520, 519, []⟩,
  ⟨504, 503, []⟩,
  ⟨512, 511, []⟩,
  ⟨520, 519, []⟩,
  ⟨504, 503, []⟩,
  ⟨512, 511, []⟩,
  ⟨520, 519, []⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma groups8195OK :
    checkGroups middlePackedData 3 [-4, 0, 4] packedBefore8195 packedAfter12283 groups8195=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem packed_no_cubic_between_8195_12283 {n : ℕ} (hn : 8195 ≤ n) (hnR : n ≤ 12283)
    (hr : n%8=3) {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  have h1 : 64*128*n < (n+1)^2 := by nlinarith
  have h2 := bernoulli_exp_bound 128 32 (by decide) (by decide) (by norm_num) n (by omega)
  have hcover := checkedGroups_sound middlePacked_sound packedBefore8195OK packedAfter12283OK groups8195OK
  refine no_cubic_in_middle_band (D:=128) (B:=6) (p:=packedBefore8195.degree) (q:=packedAfter12283.degree)
    (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (packedBefore8195.toBracket packedBefore8195OK) (packedAfter12283.toBracket packedAfter12283OK) ?_ ?_ ?_ hcover
    (by omega) hr hn hnR h1 h2 hg hd
  · rw [packedBefore8195.uLower packedBefore8195OK]
    exact nearBoundary_sound (packedBefore8195.upper_pos packedBefore8195OK) (by decide +kernel)
  · rw [packedAfter12283.uUpper packedAfter12283OK]
    exact nearBoundary_sound (packedAfter12283.lower_pos packedAfter12283OK) (by decide +kernel)
  · intro d hb hm
    have hab := abs_lt.mp hb
    simp at hm ⊢
    omega


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def packedBefore8197 : PackedBracket := bracketAt middlePackedData 1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def packedAfter12285 : PackedBracket := bracketAt middlePackedData 322

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma packedBefore8197OK : packedBefore8197.OK=true := middlePacked_sound _ (bracketAt_mem (by decide +kernel))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma packedAfter12285OK : packedAfter12285.OK=true := middlePacked_sound _ (bracketAt_mem (by decide +kernel))

private def groups8197 : List CrossingGroup := [
  ⟨501, 502, [(107, 108), (253, 255)]⟩,
  ⟨509, 510, [(111, 112), (259, 260)]⟩,
  ⟨501, 502, [(80, 82), (233, 235)]⟩,
  ⟨509, 510, [(86, 88), (238, 239)]⟩,
  ⟨501, 502, [(70, 71), (210, 211)]⟩,
  ⟨509, 510, [(75, 76), (214, 216)]⟩,
  ⟨501, 502, [(43, 44), (201, 202)]⟩,
  ⟨509, 510, [(48, 49), (205, 206)]⟩,
  ⟨501, 502, [(19, 20), (180, 181)]⟩,
  ⟨509, 510, [(23, 24), (184, 185)]⟩,
  ⟨502, 503, [(158, 159), (315, 316)]⟩,
  ⟨510, 511, [(162, 163), (319, 320)]⟩,
  ⟨502, 503, [(138, 139), (296, 297)]⟩,
  ⟨510, 511, [(142, 143), (300, 301)]⟩,
  ⟨502, 503, [(115, 116), (288, 289)]⟩,
  ⟨510, 511, [(119, 120), (292, 293)]⟩,
  ⟨502, 503, [(84, 86), (269, 270)]⟩,
  ⟨510, 511, [(91, 93), (273, 274)]⟩,
  ⟨502, 503, [(64, 66), (244, 245)]⟩,
  ⟨510, 511, [(71, 73), (248, 249)]⟩,
  ⟨502, 503, [(35, 36), (218, 219)]⟩,
  ⟨510, 511, [(39, 40), (222, 223)]⟩,
  ⟨502, 503, [(5, 7), (201, 202)]⟩,
  ⟨510, 511, [(11, 12), (206, 207)]⟩,
  ⟨503, 503, [(172, 173)]⟩,
  ⟨511, 511, [(176, 178)]⟩,
  ⟨503, 503, [(146, 147)]⟩,
  ⟨511, 511, [(151, 152)]⟩,
  ⟨503, 503, [(125, 126)]⟩,
  ⟨511, 511, [(129, 130)]⟩,
  ⟨503, 504, [(90, 91), (300, 301)]⟩,
  ⟨511, 512, [(96, 97)]⟩,
  ⟨503, 504, [(59, 60), (283, 284)]⟩,
  ⟨511, 512, [(66, 68)]⟩,
  ⟨503, 504, [(27, 28), (258, 259)]⟩,
  ⟨511, 512, [(31, 32)]⟩,
  ⟨504, 504, [(226, 227)]⟩,
  ⟨512, 512, []⟩,
  ⟨504, 504, [(199, 201)]⟩,
  ⟨512, 512, []⟩,
  ⟨504, 504, [(166, 167)]⟩,
  ⟨512, 512, []⟩,
  ⟨504, 504, [(133, 134)]⟩,
  ⟨512, 512, []⟩,
  ⟨504, 504, [(96, 97)]⟩,
  ⟨512, 512, []⟩,
  ⟨504, 504, [(54, 55)]⟩,
  ⟨512, 512, []⟩,
  ⟨504, 505, [(10, 11), (305, 306)]⟩,
  ⟨512, 513, []⟩,
  ⟨505, 505, [(277, 278)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 505, [(238, 239)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 505, [(197, 199)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 505, [(152, 153)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 505, [(101, 102)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 505, [(47, 48)]⟩,
  ⟨513, 513, []⟩,
  ⟨506, 505, []⟩,
  ⟨514, 513, []⟩,
  ⟨506, 505, []⟩,
  ⟨514, 513, []⟩,
  ⟨506, 506, [(311, 312)]⟩,
  ⟨514, 513, []⟩,
  ⟨506, 506, [(265, 266)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(192, 194)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(121, 122)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(23, 24)]⟩,
  ⟨514, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨515, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨515, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨515, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨515, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨515, 514, []⟩,
  ⟨507, 507, [(186, 187)]⟩,
  ⟨515, 515, []⟩,
  ⟨508, 507, []⟩,
  ⟨516, 515, []⟩,
  ⟨508, 507, []⟩,
  ⟨516, 515, []⟩,
  ⟨508, 507, []⟩,
  ⟨516, 515, []⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma groups8197OK :
    checkGroups middlePackedData 5 [-2, 2] packedBefore8197 packedAfter12285 groups8197=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem packed_no_cubic_between_8197_12285 {n : ℕ} (hn : 8197 ≤ n) (hnR : n ≤ 12285)
    (hr : n%8=5) {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  have h1 : 64*128*n < (n+1)^2 := by nlinarith
  have h2 := bernoulli_exp_bound 128 32 (by decide) (by decide) (by norm_num) n (by omega)
  have hcover := checkedGroups_sound middlePacked_sound packedBefore8197OK packedAfter12285OK groups8197OK
  refine no_cubic_in_middle_band (D:=128) (B:=6) (p:=packedBefore8197.degree) (q:=packedAfter12285.degree)
    (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (packedBefore8197.toBracket packedBefore8197OK) (packedAfter12285.toBracket packedAfter12285OK) ?_ ?_ ?_ hcover
    (by omega) hr hn hnR h1 h2 hg hd
  · rw [packedBefore8197.uLower packedBefore8197OK]
    exact nearBoundary_sound (packedBefore8197.upper_pos packedBefore8197OK) (by decide +kernel)
  · rw [packedAfter12285.uUpper packedAfter12285OK]
    exact nearBoundary_sound (packedAfter12285.lower_pos packedAfter12285OK) (by decide +kernel)
  · intro d hb hm
    have hab := abs_lt.mp hb
    simp at hm ⊢
    omega


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def packedBefore12291 : PackedBracket := bracketAt middlePackedData 323
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def packedAfter26107 : PackedBracket := bracketAt middlePackedData 549

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma packedBefore12291OK : packedBefore12291.OK=true := middlePacked_sound _ (bracketAt_mem (by decide +kernel))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma packedAfter26107OK : packedAfter26107.OK=true := middlePacked_sound _ (bracketAt_mem (by decide +kernel))

private def groups12291 : List CrossingGroup := [
  ⟨507, 508, [(376, 377), (467, 468)]⟩,
  ⟨507, 509, [(362, 363), (455, 456), (547, 548)]⟩,
  ⟨507, 509, [(356, 357), (451, 452), (543, 544)]⟩,
  ⟨507, 509, [(344, 345), (439, 440), (535, 536)]⟩,
  ⟨507, 509, [(331, 332), (431, 432), (527, 528)]⟩,
  ⟨508, 509, [(427, 428), (523, 524)]⟩,
  ⟨508, 509, [(418, 419), (515, 516)]⟩,
  ⟨508, 509, [(410, 411), (511, 512)]⟩,
  ⟨508, 509, [(398, 399), (503, 504)]⟩,
  ⟨508, 509, [(394, 395), (495, 496)]⟩,
  ⟨508, 509, [(382, 383), (491, 492)]⟩,
  ⟨508, 509, [(368, 369), (483, 484)]⟩,
  ⟨508, 509, [(356, 357), (479, 480)]⟩,
  ⟨508, 509, [(340, 341), (471, 472)]⟩,
  ⟨508, 509, [(327, 328), (459, 460)]⟩,
  ⟨509, 509, [(447, 448)]⟩,
  ⟨509, 509, [(435, 436)]⟩,
  ⟨509, 509, [(427, 428)]⟩,
  ⟨509, 509, [(414, 415)]⟩,
  ⟨509, 509, [(402, 403)]⟩,
  ⟨509, 510, [(390, 391), (543, 544)]⟩,
  ⟨509, 510, [(372, 373), (531, 532)]⟩,
  ⟨509, 510, [(356, 357), (519, 520)]⟩,
  ⟨509, 510, [(336, 337), (511, 512)]⟩,
  ⟨510, 510, [(499, 500)]⟩,
  ⟨510, 510, [(487, 488)]⟩,
  ⟨510, 510, [(479, 480)]⟩,
  ⟨510, 510, [(463, 464)]⟩,
  ⟨510, 510, [(443, 444)]⟩,
  ⟨510, 510, [(427, 428)]⟩,
  ⟨510, 510, [(406, 407)]⟩,
  ⟨510, 510, [(386, 387)]⟩,
  ⟨510, 510, [(356, 357)]⟩,
  ⟨511, 510, []⟩,
  ⟨511, 510, []⟩,
  ⟨511, 510, []⟩,
  ⟨511, 510, []⟩,
  ⟨511, 510, []⟩,
  ⟨511, 511, [(543, 544)]⟩,
  ⟨511, 511, [(511, 512)]⟩,
  ⟨511, 511, [(479, 480)]⟩,
  ⟨511, 511, [(427, 428)]⟩,
  ⟨511, 511, [(356, 357)]⟩,
  ⟨512, 511, []⟩,
  ⟨512, 511, []⟩,
  ⟨512, 511, []⟩,
  ⟨512, 511, []⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma groups12291OK :
    checkGroups middlePackedData 3 [0] packedBefore12291 packedAfter26107 groups12291=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem packed_no_cubic_between_12291_26107 {n : ℕ} (hn : 12291 ≤ n) (hnR : n ≤ 26107)
    (hr : n%8=3) {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  have h1 : 64*192*n < (n+1)^2 := by nlinarith
  have h2 := bernoulli_exp_bound 192 32 (by decide) (by decide) (by norm_num) n (by omega)
  have hcover := checkedGroups_sound middlePacked_sound packedBefore12291OK packedAfter26107OK groups12291OK
  refine no_cubic_in_middle_band (D:=192) (B:=4) (p:=packedBefore12291.degree) (q:=packedAfter26107.degree)
    (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (packedBefore12291.toBracket packedBefore12291OK) (packedAfter26107.toBracket packedAfter26107OK) ?_ ?_ ?_ hcover
    (by omega) hr hn hnR h1 h2 hg hd
  · rw [packedBefore12291.uLower packedBefore12291OK]
    exact nearBoundary_sound (packedBefore12291.upper_pos packedBefore12291OK) (by decide +kernel)
  · rw [packedAfter26107.uUpper packedAfter26107OK]
    exact nearBoundary_sound (packedAfter26107.lower_pos packedAfter26107OK) (by decide +kernel)
  · intro d hb hm
    have hab := abs_lt.mp hb
    simp at hm ⊢
    omega


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def packedBefore12293 : PackedBracket := bracketAt middlePackedData 324
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def packedAfter26109 : PackedBracket := bracketAt middlePackedData 550

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma packedBefore12293OK : packedBefore12293.OK=true := middlePacked_sound _ (bracketAt_mem (by decide +kernel))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma packedAfter26109OK : packedAfter26109.OK=true := middlePacked_sound _ (bracketAt_mem (by decide +kernel))

private def groups12293 : List CrossingGroup := [
  ⟨503, 504, [(374, 375), (465, 466)]⟩,
  ⟨511, 512, [(378, 379)]⟩,
  ⟨503, 505, [(360, 361), (453, 454), (545, 546)]⟩,
  ⟨511, 513, [(364, 365)]⟩,
  ⟨503, 505, [(354, 355), (449, 450), (541, 542)]⟩,
  ⟨511, 513, [(358, 359)]⟩,
  ⟨503, 505, [(342, 343), (437, 438), (533, 534)]⟩,
  ⟨511, 513, [(346, 347)]⟩,
  ⟨503, 505, [(329, 330), (429, 430), (525, 526)]⟩,
  ⟨511, 513, [(333, 334)]⟩,
  ⟨504, 505, [(425, 426), (521, 522)]⟩,
  ⟨512, 513, []⟩,
  ⟨504, 505, [(416, 417), (513, 514)]⟩,
  ⟨512, 513, []⟩,
  ⟨504, 505, [(408, 409), (509, 510)]⟩,
  ⟨512, 513, []⟩,
  ⟨504, 505, [(396, 397), (501, 502)]⟩,
  ⟨512, 513, []⟩,
  ⟨504, 505, [(392, 393), (493, 494)]⟩,
  ⟨512, 513, []⟩,
  ⟨504, 505, [(380, 381), (489, 490)]⟩,
  ⟨512, 513, []⟩,
  ⟨504, 505, [(366, 367), (481, 482)]⟩,
  ⟨512, 513, []⟩,
  ⟨504, 505, [(353, 354), (477, 478)]⟩,
  ⟨512, 513, []⟩,
  ⟨504, 505, [(338, 339), (469, 470)]⟩,
  ⟨512, 513, []⟩,
  ⟨504, 505, [(325, 326), (457, 458)]⟩,
  ⟨512, 513, []⟩,
  ⟨505, 505, [(445, 446)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 505, [(433, 434)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 505, [(424, 425)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 505, [(412, 413)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 505, [(400, 401)]⟩,
  ⟨513, 513, []⟩,
  ⟨505, 506, [(388, 389), (539, 540)]⟩,
  ⟨513, 514, []⟩,
  ⟨505, 506, [(370, 371), (529, 530)]⟩,
  ⟨513, 514, []⟩,
  ⟨505, 506, [(352, 353), (517, 518)]⟩,
  ⟨513, 514, []⟩,
  ⟨505, 506, [(334, 335), (507, 508)]⟩,
  ⟨513, 514, []⟩,
  ⟨506, 506, [(497, 498)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(485, 486)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(475, 476)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(461, 462)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(441, 442)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(422, 423)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(404, 405)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(384, 385)]⟩,
  ⟨514, 514, []⟩,
  ⟨506, 506, [(350, 351)]⟩,
  ⟨514, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨514, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨515, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨515, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨515, 514, []⟩,
  ⟨507, 506, []⟩,
  ⟨515, 514, []⟩,
  ⟨507, 507, [(537, 538)]⟩,
  ⟨515, 515, []⟩,
  ⟨507, 507, [(505, 506)]⟩,
  ⟨515, 515, []⟩,
  ⟨507, 507, [(473, 474)]⟩,
  ⟨515, 515, []⟩,
  ⟨507, 507, [(420, 421)]⟩,
  ⟨515, 515, []⟩,
  ⟨507, 507, [(348, 349)]⟩,
  ⟨515, 515, []⟩,
  ⟨508, 507, []⟩,
  ⟨516, 515, []⟩,
  ⟨508, 507, []⟩,
  ⟨516, 515, []⟩,
  ⟨508, 507, []⟩,
  ⟨516, 515, []⟩,
  ⟨508, 507, []⟩,
  ⟨516, 515, []⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma groups12293OK :
    checkGroups middlePackedData 5 [-2, 2] packedBefore12293 packedAfter26109 groups12293=true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem packed_no_cubic_between_12293_26109 {n : ℕ} (hn : 12293 ≤ n) (hnR : n ≤ 26109)
    (hr : n%8=5) {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  have h1 : 64*192*n < (n+1)^2 := by nlinarith
  have h2 := bernoulli_exp_bound 192 32 (by decide) (by decide) (by norm_num) n (by omega)
  have hcover := checkedGroups_sound middlePacked_sound packedBefore12293OK packedAfter26109OK groups12293OK
  refine no_cubic_in_middle_band (D:=192) (B:=4) (p:=packedBefore12293.degree) (q:=packedAfter26109.degree)
    (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (packedBefore12293.toBracket packedBefore12293OK) (packedAfter26109.toBracket packedAfter26109OK) ?_ ?_ ?_ hcover
    (by omega) hr hn hnR h1 h2 hg hd
  · rw [packedBefore12293.uLower packedBefore12293OK]
    exact nearBoundary_sound (packedBefore12293.upper_pos packedBefore12293OK) (by decide +kernel)
  · rw [packedAfter26109.uUpper packedAfter26109OK]
    exact nearBoundary_sound (packedAfter26109.lower_pos packedAfter26109OK) (by decide +kernel)
  · intro d hb hm
    have hab := abs_lt.mp hb
    simp at hm ⊢
    omega


end OMA.A115257Cubic

/- The Euclidean floor-sum recursion used to test for integral cubic coefficients. -/

namespace OMA.A115257Cubic

open Finset

private def floorSum (n m a b : ℕ) : ℕ := ∑ i ∈ range n, (a*i+b)/m

private def lattice (n m a b : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range n).sigma fun i => Icc 1 ((a*i+b)/m)

private lemma card_lattice (n m a b : ℕ) : (lattice n m a b).card = floorSum n m a b := by
  rw [lattice,card_sigma]
  unfold floorSum
  apply sum_congr rfl
  intro i hi
  simp [Nat.card_Icc]

private lemma mem_lattice {n m a b : ℕ} (hm : 0 < m) (i j : ℕ) :
    (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ lattice n m a b ↔ i < n ∧ 1 ≤ j ∧ j*m ≤ a*i+b := by
  simp [lattice,Finset.mem_sigma,Finset.mem_Icc,Nat.le_div_iff_mul_le hm]

/-- Transposition of the lattice region gives the reciprocal quotient sum. -/
theorem floorSum_reciprocal {n m a b : ℕ} (ha : 0 < a) (hm : 0 < m) (hb : b < m) :
    floorSum n m a b = floorSum ((a*n+b)/m) a m ((a*n+b)%m) := by
  let q := (a*n+b)/m
  let r := (a*n+b)%m
  change floorSum n m a b = floorSum q a m r
  have hqr : q*m+r = a*n+b := by simpa only [q,r,mul_comm,add_comm] using Nat.mod_add_div (a*n+b) m
  have forward (i j : ℕ) (h : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ lattice n m a b) :
      (⟨q-j,n-i⟩ : Σ _ : ℕ, ℕ) ∈ lattice q a m r := by
    obtain ⟨hi,hj,hij⟩ := (mem_lattice hm i j).mp h
    have hjq : j ≤ q := (Nat.le_div_iff_mul_le hm).mpr
      (hij.trans (Nat.add_le_add_right (Nat.mul_le_mul_left a hi.le) b))
    have hmi : (n-i)*a + i*a = n*a := by rw [← Nat.add_mul,Nat.sub_add_cancel hi.le]
    have hmj : m*(q-j)+m*j = m*q := by rw [← Nat.mul_add,Nat.sub_add_cancel hjq]
    refine (mem_lattice ha _ _).mpr ⟨by omega,by omega,?_⟩
    nlinarith only [hmi,hmj,hqr,hij]
  have backward (y x : ℕ) (h : (⟨y,x⟩ : Σ _ : ℕ, ℕ) ∈ lattice q a m r) :
      (⟨n-x,q-y⟩ : Σ _ : ℕ, ℕ) ∈ lattice n m a b := by
    obtain ⟨hy,hx,hyx⟩ := (mem_lattice ha y x).mp h
    have hmy : m*(y+1) ≤ m*q := Nat.mul_le_mul_left m (by omega)
    have hllt : m*y+r < a*n := by nlinarith only [hmy,hqr,hb]
    have hxn : x < n := by
      apply (Nat.mul_lt_mul_left ha).mp
      simpa only [mul_comm] using hyx.trans_lt hllt
    have hmj : (q-y)*m+y*m = q*m := by rw [← Nat.add_mul,Nat.sub_add_cancel hy.le]
    have hmi : a*(n-x)+a*x = a*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hxn.le]
    refine (mem_lattice hm _ _).mpr ⟨by omega,by omega,?_⟩
    nlinarith only [hmj,hmi,hqr,hyx]
  rw [← card_lattice,← card_lattice]
  refine card_bij' (fun z _ => ⟨q-z.2,n-z.1⟩) (fun z _ => ⟨n-z.2,q-z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    exact forward i j h
  · rintro ⟨y,x⟩ h
    exact backward y x h
  · rintro ⟨i,j⟩ h
    have hf := forward i j h
    obtain ⟨hi,_,hij⟩ := (mem_lattice hm i j).mp h
    have hjq : j ≤ q := (Nat.le_div_iff_mul_le hm).mpr
      (hij.trans (Nat.add_le_add_right (Nat.mul_le_mul_left a hi.le) b))
    change (⟨n-(n-i),q-(q-j)⟩ : Σ _ : ℕ, ℕ) = ⟨i,j⟩
    rw [show n-(n-i)=i by omega, show q-(q-j)=j by omega]
  · rintro ⟨y,x⟩ h
    have hf := backward y x h
    obtain ⟨hy,_,hyx⟩ := (mem_lattice ha y x).mp h
    have hmy : m*(y+1) ≤ m*q := Nat.mul_le_mul_left m (by omega)
    have hllt : m*y+r < a*n := by nlinarith only [hmy,hqr,hb]
    have hxn : x < n := by
      apply (Nat.mul_lt_mul_left ha).mp
      simpa only [mul_comm] using hyx.trans_lt hllt
    change (⟨q-(q-y),n-(n-x)⟩ : Σ _ : ℕ, ℕ) = ⟨y,x⟩
    rw [show q-(q-y)=y by omega, show n-(n-x)=x by omega]

private lemma div_term (a b m i : ℕ) (hm : 0 < m) :
    (a*i+b)/m = (a/m)*i+b/m+((a%m)*i+b%m)/m := by
  have ha := congrArg (fun x : ℕ => x*i) (Nat.mod_add_div a m)
  have hb := Nat.mod_add_div b m
  have h : a*i+b = (a%m)*i+b%m+m*((a/m)*i+b/m) := by
    nlinarith only [ha,hb]
  rw [h,Nat.add_mul_div_left _ _ hm]
  exact Nat.add_comm _ _

lemma floorSum_mod (n m a b : ℕ) (hm : 0 < m) :
    floorSum n m a b = (a/m)*(n*(n-1)/2)+n*(b/m)+floorSum n m (a%m) (b%m) := by
  unfold floorSum
  simp_rw [div_term a b m _ hm]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_id]
  simp

/-- The executable reciprocal recursion for quotient sums. -/
private def floorSumFast (n m a b : ℕ) : ℕ :=
  if hm : m = 0 then 0 else
    let aa := a % m
    let bb := b % m
    let baseSum := (a/m)*(n*(n-1)/2)+n*(b/m)
    if aa = 0 then baseSum else
      baseSum + floorSumFast ((aa*n+bb)/m) aa m ((aa*n+bb)%m)
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hm)

theorem floorSumFast_correct (n m a b : ℕ) : floorSumFast n m a b = floorSum n m a b := by
  induction m using Nat.strong_induction_on generalizing n a b with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      rw [floorSumFast]
      simp [floorSum]
    · have hm' := Nat.pos_of_ne_zero hm
      have hb := Nat.mod_lt b hm'
      rw [floorSumFast, dif_neg hm, floorSum_mod n m a b hm']
      by_cases ha : a%m = 0
      · simp [ha,floorSum,Nat.div_eq_of_lt hb]
      · simp only [if_neg ha]
        rw [floorSum_reciprocal (Nat.pos_of_ne_zero ha) hm' hb]
        rw [ih (a%m) (Nat.mod_lt _ hm')]

end OMA.A115257Cubic

/- A zero quotient sum certifies that the reciprocal bracket contains no integral cubic root. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257

private def floorSumZ (n m a : ℕ) (b : ℤ) : ℤ :=
  (n : ℤ)*(b/(m : ℤ)) + (floorSumFast n m a (b % (m : ℤ)).toNat : ℤ)

lemma floorSumZ_correct (n m a : ℕ) (b : ℤ) (hm : 0 < m) :
    floorSumZ n m a b = ∑ i ∈ Finset.range n, ((a : ℤ)*i+b)/(m : ℤ) := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc : ((b % (m : ℤ)).toNat : ℤ) = b % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm')
  have he (i : ℕ) : ((a : ℤ)*i+b)/(m : ℤ) = b/(m : ℤ) +
      (((a*i+(b%(m:ℤ)).toNat)/m : ℕ) : ℤ) := by
    rw [Int.natCast_ediv,Int.natCast_add,Int.natCast_mul,hc]
    have hb := Int.emod_add_mul_ediv b (m:ℤ)
    calc
      ((a : ℤ)*i+b)/(m:ℤ) =
          ((a:ℤ)*i+b%(m:ℤ)+(m:ℤ)*(b/(m:ℤ)))/(m:ℤ) := by congr 1; linarith
      _ = _ := by rw [Int.add_mul_ediv_left _ _ hm',add_comm]
  simp_rw [he,Finset.sum_add_distrib]
  unfold floorSumZ
  rw [floorSumFast_correct]
  simp [floorSum,Nat.cast_sum]

private lemma abs_cubic_difference {u v : ℝ} (hu : 0 ≤ u) (hu17 : u ≤ 17)
    (hv : 0 ≤ v) (hv17 : v ≤ 17) {a b : ℤ} (ha : |a| < 48) (hb : |b| < 768) :
    |(u^3-(a:ℝ)*u^2+(b:ℝ)*u) - (v^3-(a:ℝ)*v^2+(b:ℝ)*v)| ≤ 4096*|u-v| := by
  have har : |(a:ℝ)| < 48 := by exact_mod_cast ha
  have hbr : |(b:ℝ)| < 768 := by exact_mod_cast hb
  have hfac : (u^3-(a:ℝ)*u^2+(b:ℝ)*u) - (v^3-(a:ℝ)*v^2+(b:ℝ)*v) =
      (u-v)*(u^2+u*v+v^2-(a:ℝ)*(u+v)+(b:ℝ)) := by ring
  have hsq (x y : ℝ) (hx : 0 ≤ x) (hx17 : x ≤ 17) (hy : 0 ≤ y) (hy17 : y ≤ 17) :
      0 ≤ x*y ∧ x*y ≤ 289 := by
    refine ⟨mul_nonneg hx hy, ?_⟩
    exact (mul_le_mul hx17 hy17 hy (by norm_num)).trans (by norm_num)
  have h1 := hsq u u hu hu17 hu hu17
  have h2 := hsq u v hu hu17 hv hv17
  have h3 := hsq v v hv hv17 hv hv17
  have hA : |(a:ℝ)*(u+v)| ≤ 1632 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ u+v)]
    exact (mul_le_mul har.le (by linarith : u+v ≤ 34) (by linarith) (by norm_num)).trans (by norm_num)
  have hB : |u^2+u*v+v^2-(a:ℝ)*(u+v)+(b:ℝ)| ≤ 4096 := by
    calc
      |u^2+u*v+v^2-(a:ℝ)*(u+v)+(b:ℝ)| ≤
          |u^2+u*v+v^2-(a:ℝ)*(u+v)|+|(b:ℝ)| := abs_add_le _ _
      _ ≤ |u^2+u*v+v^2|+|(a:ℝ)*(u+v)|+|(b:ℝ)| :=
        add_le_add (by simpa [sub_eq_add_neg] using
          (abs_add_le (u^2+u*v+v^2) (-(a:ℝ)*(u+v)))) le_rfl
      _ ≤ 4096 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ u^2+u*v+v^2)]
        nlinarith [h1.2,h2.2,h3.2,hA,hbr]
  rw [hfac,abs_mul,mul_comm (4096:ℝ)]
  exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)

private def offset (S C : ℕ) (a : ℤ) : ℤ :=
  (C : ℤ)^3-a*(C : ℤ)^2*S-766*(C : ℤ)*S^2-4*(S : ℤ)^3

private def cubicFloorTest (S C E : ℕ) (a : ℤ) : ℤ :=
  floorSumZ 767 (8*S^3) (2*C*S^2) (offset S C a+E) -
    floorSumZ 767 (8*S^3) (2*C*S^2) (offset S C a-E-1)

private lemma positive_floor_difference {M : ℕ} (hM : 0 < M) {x e j : ℤ}
    (hlo : x-e ≤ (M : ℤ)*j) (hhi : (M : ℤ)*j ≤ x+e) :
    0 < (x+e)/(M:ℤ)-(x-e-1)/(M:ℤ) := by
  have hm : (0:ℤ)<M := by exact_mod_cast hM
  have htop : j ≤ (x+e)/(M:ℤ) := (Int.le_ediv_iff_mul_le hm).mpr (by simpa [mul_comm] using hhi)
  have hbot : (x-e-1)/(M:ℤ) < j := by
    apply (Int.ediv_lt_iff_lt_mul hm).mpr
    rw [mul_comm]
    omega
  omega

private lemma bounded_even_index {z : ℤ} (h2 : (2:ℤ) ∣ z) {B : ℕ} (h : |z| ≤ (2*B : ℕ)) :
    ∃ i : ℕ, i < 2*B+1 ∧ z = -2*(B:ℤ)+2*(i:ℤ) := by
  obtain ⟨d,hd⟩ := h2
  have hbound := abs_le.mp h
  push_cast at hbound
  let i := (d+(B:ℤ)).toNat
  have he : (i:ℤ) = d+(B:ℤ) := Int.toNat_of_nonneg (by omega)
  exact ⟨i, by omega, by omega⟩

/-- A zero certificate excludes every integral cubic compatible with the bracket. -/
theorem no_integer_cubic_of_floor_tests {S C E : ℕ} (hS : 0 < S) (hC : C ≤ 17*S)
    (hcheck : ∀ i : Fin 47, cubicFloorTest S C E (-46+2*(i.val:ℤ)) = 0)
    {u : ℝ} (hu : 0 ≤ u) (hu17 : u ≤ 17)
    (herr : 4096*|u-(C:ℝ)/(S:ℝ)| ≤ (E:ℝ)/(S:ℝ)^3)
    {a b c : ℤ} (ha2 : (2:ℤ) ∣ a) (hb2 : (2:ℤ) ∣ b) (hc8 : c%8 = 4)
    (ha : |a| < 48) (hb : |b| < 768)
    (hEq : (c:ℝ) = u^3-(a:ℝ)*u^2+(b:ℝ)*u) : False := by
  have hSa : (0:ℝ)<S := by exact_mod_cast hS
  have hCv : (C:ℝ)/(S:ℝ) ≤ 17 := (div_le_iff₀ hSa).mpr (by exact_mod_cast hC)
  have ha' : |a| ≤ ((2*23:ℕ):ℤ) := by
    obtain ⟨x,hx⟩ := ha2
    have h := abs_lt.mp ha
    apply abs_le.mpr
    constructor <;> omega
  have hb' : |b| ≤ ((2*383:ℕ):ℤ) := by
    obtain ⟨x,hx⟩ := hb2
    have h := abs_lt.mp hb
    apply abs_le.mpr
    constructor <;> omega
  obtain ⟨i,hi,hai⟩ := bounded_even_index ha2 ha'
  obtain ⟨j,hj,hbj⟩ := bounded_even_index hb2 hb'
  have hzero := hcheck ⟨i,hi⟩
  have haform : a = -46+2*(i:ℤ) := by simpa using hai
  have hbform : b = -766+2*(j:ℤ) := by simpa using hbj
  have hj' : j < 767 := by omega
  rw [← haform] at hzero
  have hdist := (abs_cubic_difference hu hu17 (by positivity) hCv ha hb).trans herr
  rw [← hEq] at hdist
  have hdist' : |(c:ℝ) - ((C:ℝ)/(S:ℝ))^3 + (a:ℝ)*((C:ℝ)/(S:ℝ))^2 -
      (b:ℝ)*((C:ℝ)/(S:ℝ))| ≤ (E:ℝ)/(S:ℝ)^3 := by
    convert hdist using 1
    congr 1
    ring
  have h8 : c = 4 + 8*(c/8) := by omega
  let M := 8*S^3
  let step := 2*C*S^2
  let z := offset S C a + (step:ℤ)*j
  have hM : 0 < M := by dsimp [M]; positivity
  have hdistZ : |(M:ℤ)*(c/8) - z| ≤ (E:ℤ) := by
    have eq : ((M:ℤ)*(c/8)-z : ℤ) = (c:ℤ)*(S:ℤ)^3 -
        ((C:ℤ)^3-a*(C:ℤ)^2*S+b*(C:ℤ)*S^2) := by
      dsimp [M,z,step,offset]
      push_cast
      conv_rhs => rw [h8,hbform]
      ring
    rw [eq]
    rw [← Int.cast_le (R:=ℝ),Int.cast_abs]
    have hs3 : (0:ℝ)<(S:ℝ)^3 := by positivity
    have hh := mul_le_mul_of_nonneg_right hdist' hs3.le
    rw [div_mul_cancel₀ _ hs3.ne', ← abs_of_pos hs3, ← abs_mul] at hh
    push_cast
    convert hh using 2 <;> field_simp <;> ring
  have hlo : z-E ≤ (M:ℤ)*(c/8) := by have := (abs_le.mp hdistZ).1; omega
  have hhi : (M:ℤ)*(c/8) ≤ z+E := by have := (abs_le.mp hdistZ).2; omega
  have hpos := positive_floor_difference hM hlo hhi
  have hn (k : ℕ) : 0 ≤
      (((step:ℤ)*k+offset S C a+E)/(M:ℤ) - ((step:ℤ)*k+offset S C a-E-1)/(M:ℤ)) := by
    apply sub_nonneg.mpr
    have hm : (0:ℤ) < M := by exact_mod_cast hM
    apply (Int.le_ediv_iff_mul_le hm).mpr
    refine (Int.ediv_mul_le _ hm.ne').trans ?_
    have hE : (0 : ℤ) ≤ E := by positivity
    linarith only [hE]
  unfold cubicFloorTest at hzero
  change floorSumZ 767 M step (offset S C a+E) -
    floorSumZ 767 M step (offset S C a-E-1) = 0 at hzero
  rw [floorSumZ_correct _ _ _ _ hM,floorSumZ_correct _ _ _ _ hM,← Finset.sum_sub_distrib] at hzero
  have hp : 0 < (((step:ℤ)*j+(offset S C a+E))/(M:ℤ) -
    ((step:ℤ)*j+(offset S C a-E-1))/(M:ℤ)) := by
    convert hpos using 3 <;> dsimp [z] <;> ring
  have hsum := Finset.single_le_sum (s:=Finset.range 767)
    (f:=fun k : ℕ => ((step:ℤ)*k+(offset S C a+E))/(M:ℤ) -
      ((step:ℤ)*k+(offset S C a-E-1))/(M:ℤ))
    (fun k _ => by simpa [add_assoc,sub_eq_add_neg] using hn k) (Finset.mem_range.mpr hj')
  omega

end OMA.A115257Cubic

/- Compare two quotient sums with a shared Euclidean recursion. -/

namespace OMA.A115257Cubic

private def floorPairs : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, n, m, a, b, c =>
    if n=0 then true
    else if b/m ≠ c/m then false
    else if n=1 then true
    else
      let d := a%m
      if d=0 then true
      else
        let x := d*n+b%m
        let y := d*n+c%m
        if x/m ≠ y/m then false
        else floorPairs fuel (x/m) d m (x%m) (y%m)

lemma floorPairs_sound {fuel n m a b c : ℕ} (hm : 0 < m)
    (h : floorPairs fuel n m a b c = true) : floorSum n m a b = floorSum n m a c := by
  induction fuel generalizing n m a b c with
  | zero => simp [floorPairs] at h
  | succ fuel ih =>
    rw [floorPairs] at h
    by_cases hn0 : n=0
    · simp [floorSum,hn0]
    simp only [if_neg hn0] at h
    have hq : b/m = c/m := by
      by_contra hne
      simp [hne] at h
    simp only [hq, ne_self_iff_false,if_false] at h
    by_cases hn1 : n=1
    · simpa [floorSum,hn1] using hq
    simp only [if_neg hn1] at h
    rw [floorSum_mod n m a b hm, floorSum_mod n m a c hm,hq]
    congr 1
    by_cases ha : a%m=0
    · simp [ha, floorSum, Nat.div_eq_of_lt (Nat.mod_lt b hm),Nat.div_eq_of_lt (Nat.mod_lt c hm)]
    simp only [if_neg ha] at h
    have ha' : 0 < a%m := Nat.pos_of_ne_zero ha
    rw [floorSum_reciprocal ha' hm (Nat.mod_lt b hm),floorSum_reciprocal ha' hm (Nat.mod_lt c hm)]
    have he : (a%m*n+b%m)/m = (a%m*n+c%m)/m := by
      by_contra hne
      simp only [if_pos hne] at h
      contradiction
    simp only [he,ne_self_iff_false,if_false] at h
    rw [he]
    exact ih ha' h

private def floorPairsZ (n m a : ℕ) (b c : ℤ) : Bool :=
  decide (b/(m:ℤ) = c/(m:ℤ)) &&
    floorPairs 32 n m a (b%(m:ℤ)).toNat (c%(m:ℤ)).toNat

lemma floorPairsZ_sound {n m a : ℕ} {b c : ℤ} (hm : 0 < m)
    (h : floorPairsZ n m a b c = true) : floorSumZ n m a b = floorSumZ n m a c := by
  simp only [floorPairsZ,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold floorSumZ
  rw [h.1, floorSumFast_correct,floorSumFast_correct,floorPairs_sound hm h.2]

private def pairCubicCheck (S C E : ℕ) (a : ℤ) : Bool :=
  let m := 8*S^3
  let b := (C:ℤ)^3-a*(C:ℤ)^2*S-766*(C:ℤ)*S^2-4*(S:ℤ)^3
  let step := 2*C*S^2
  floorPairsZ 767 m step (b-E-1) (b+E)

lemma pairCubicCheck_sound {S C E : ℕ} (hS : 0 < S) {a : ℤ}
    (h : pairCubicCheck S C E a = true) : cubicFloorTest S C E a = 0 := by
  let m := 8*S^3
  let b := (C:ℤ)^3-a*(C:ℤ)^2*S-766*(C:ℤ)*S^2-4*(S:ℤ)^3
  let step := 2*C*S^2
  change floorPairsZ 767 m step (b-E-1) (b+E) = true at h
  have hm : 0 < m := by dsimp [m]; positivity
  change floorSumZ 767 m step (b+E)-floorSumZ 767 m step (b-E-1) = 0
  rw [floorPairsZ_sound hm h,sub_self]

private def pairRowChecks (S C E : ℕ) : Bool :=
  (List.range 47).all (fun i => pairCubicCheck S C E (-46+2*(i:ℤ)))

lemma pairRowChecks_sound {S C E : ℕ} (hS : 0 < S) (h : pairRowChecks S C E = true) :
    ∀ i : Fin 47, cubicFloorTest S C E (-46+2*(i.val:ℤ)) = 0 := by
  intro i
  exact pairCubicCheck_sound hS (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))

end OMA.A115257Cubic

/- Checked interval certificates for the remaining odd degrees. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257 OMA.A115257Cubic.Dyadic

private def rootScale : ℕ := 2^160
private def cubicScale : ℕ := 2^63

private structure LowRecord where
  tLo : ℕ
  tHi : ℕ
  uLo : ℕ
  uHi : ℕ
  center : ℕ
  start : Interval
  depth : ℕ

private def LowRecord.error (d : LowRecord) : ℕ :=
  4096 * max (d.center-d.uLo) (d.uHi-d.center) * cubicScale^2

private def LowRecord.boundsOK (d : LowRecord) : Bool :=
  decide (0 < d.tLo ∧ d.tLo ≤ d.tHi ∧
    d.uLo*d.tHi ≤ 16*cubicScale*rootScale ∧
    16*cubicScale*rootScale ≤ d.uHi*d.tLo ∧
    d.uLo ≤ d.center ∧ d.center ≤ d.uHi ∧
    d.uHi ≤ 17*cubicScale ∧ d.center < 16*cubicScale)

private def LowRecord.signsOK (d : LowRecord) (n : ℕ) : Bool :=
  if n < 127 then
    smallSign rootScale d.tLo (smallBase.take (n+1)) true &&
    smallSign rootScale d.tHi (smallBase.take (n+1)) false
  else decide (d.depth ≤ 100) &&
    decide (approxCoeff (n+1) anchor128 = d.start) &&
    certifiedSignFrom rootScale d.tLo (n+1) d.depth 100 base100 d.start true &&
    certifiedSignFrom rootScale d.tHi (n+1) d.depth 100 base100 d.start false

private def LowRecord.coeffOK (d : LowRecord) : Bool :=
  pairRowChecks cubicScale d.center d.error

private def LowRecord.OK (d : LowRecord) (n : ℕ) : Bool :=
  (d.boundsOK && d.signsOK n) && d.coeffOK

theorem no_cubic_of_low_record {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    (d : LowRecord) (h : d.OK n = true)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  simp only [LowRecord.OK,Bool.and_eq_true] at h
  have hBounds := h.1.1
  have hSigns := h.1.2
  have hCoeff := h.2
  simp only [LowRecord.boundsOK,decide_eq_true_eq] at hBounds
  obtain ⟨hT0, hTord, huL, huR, hULC,hCUR,hUR17,hC16⟩ := hBounds
  have hS : (0:ℤ) < (rootScale:ℤ) := by decide
  have hS' : (0:ℝ) < (rootScale:ℝ) := by exact_mod_cast hS
  have hD : 0 < cubicScale := by decide
  have hD' : (0:ℝ) < (cubicScale:ℝ) := by exact_mod_cast hD
  have hNegL : (0:ℤ) ≤ (d.tLo:ℤ) := by positivity
  have hNegR : (0:ℤ) ≤ (d.tHi:ℤ) := by positivity
  have hSigned :
      0 < altSum ((d.tLo:ℝ)/rootScale) (n+1) normalizedQ ∧
      altSum ((d.tHi:ℝ)/rootScale) (n+1) normalizedQ < 0 := by
    unfold LowRecord.signsOK at hSigns
    split_ifs at hSigns with hs
    · simp only [Bool.and_eq_true] at hSigns
      have hc := smallBase_sound (m:=n+1) (by omega)
      have hp := small_sign_pos hS hNegL hc hSigns.1
      have hq := small_sign_neg hS hNegR hc hSigns.2
      push_cast at hp hq
      exact ⟨hp,hq⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hSigns
      obtain ⟨⟨⟨hK, hStart⟩, hPos⟩,hNeg⟩ := hSigns
      have hStart' : Contains rootScale d.start (normalizedQ (n+1)) := by
        rw [← hStart]
        exact approxCoeff_sound hS (by omega) anchor128_sound
      have hm : Even (n+1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k+1,by omega⟩
      have hp := certifiedSignFrom_pos hS hm hK base100_sound hStart' hPos
      have hq := certifiedSignFrom_neg hS hm hK base100_sound hStart' hNeg
      push_cast at hp hq
      exact ⟨hp,hq⟩
  let l : ℝ := d.tLo/rootScale
  let r : ℝ := d.tHi/rootScale
  have hL : 0 < l := div_pos (by exact_mod_cast hT0) hS'
  have hLR : l ≤ r := div_le_div_of_nonneg_right (by exact_mod_cast hTord) hS'.le
  intro hdiv
  obtain ⟨a,b,c,ha2,hb2,hc,ha,hb,_,u,hlo,hhi,hcval⟩ :=
    cubic_candidate_in_bracket (by omega) ho hL hLR hSigned.1 hSigned.2 hg hd hdiv
  have htlo : (0:ℝ) < d.tLo := by exact_mod_cast hT0
  have hthi : (0:ℝ) < d.tHi := by exact_mod_cast (hT0.trans_le hTord)
  have hLow : (d.uLo:ℝ)/cubicScale ≤ u := by
    apply le_trans _ hlo
    change _ ≤ 16/((d.tHi:ℝ)/rootScale)
    rw [div_div_eq_mul_div,div_le_div_iff₀ hD' hthi]
    exact_mod_cast huL
  have hHigh : u ≤ (d.uHi:ℝ)/cubicScale := by
    apply le_trans hhi _
    change 16/((d.tLo:ℝ)/rootScale) ≤ _
    rw [div_div_eq_mul_div,div_le_div_iff₀ htlo hD']
    exact_mod_cast huR
  have hu : 0 ≤ u := (by positivity : 0 ≤ (d.uLo:ℝ)/cubicScale).trans hLow
  have hu17 : u ≤ 17 := hHigh.trans ((div_le_iff₀ hD').mpr (by exact_mod_cast hUR17))
  let diff := max (d.center-d.uLo) (d.uHi-d.center)
  have hlo' : (d.center:ℝ)-(d.uLo:ℝ) ≤ diff := by
    rw [← Nat.cast_sub hULC]
    exact_mod_cast (le_max_left (d.center-d.uLo) (d.uHi-d.center))
  have hhi' : (d.uHi:ℝ)-(d.center:ℝ) ≤ diff := by
    rw [← Nat.cast_sub hCUR]
    exact_mod_cast (le_max_right (d.center-d.uLo) (d.uHi-d.center))
  have hd1 : |u-(d.center:ℝ)/cubicScale| ≤ (diff:ℝ)/cubicScale := by
    rw [abs_le]
    constructor
    · have hl := div_le_div_of_nonneg_right hlo' hD'.le
      rw [sub_div] at hl
      linarith only [hl,hLow]
    · have hh := div_le_div_of_nonneg_right hhi' hD'.le
      rw [sub_div] at hh
      linarith only [hh,hHigh]
  have hdist : 4096*|u-(d.center:ℝ)/cubicScale| ≤ (d.error:ℝ)/(cubicScale:ℝ)^3 := by
    refine (mul_le_mul_of_nonneg_left hd1 (by norm_num)).trans_eq ?_
    unfold LowRecord.error
    change _ = ((4096*diff*cubicScale^2:ℕ):ℝ)/(cubicScale:ℝ)^3
    push_cast
    field_simp
  have hCheck : ∀ i : Fin 47, cubicFloorTest cubicScale d.center d.error (-46+2*(i.val:ℤ)) = 0 := by
    exact pairRowChecks_sound hD hCoeff
  exact no_integer_cubic_of_floor_tests hD (hC16.le.trans (by omega)) hCheck
    hu hu17 hdist ha2 hb2 hc ha hb hcval

/-- Degree at position i in the ordered list of eligible odd degrees from 11. -/
private def lowDegree (i : ℕ) : ℕ := 8*(i/2+1)+(if i%2=0 then 3 else 5)

lemma lowDegree_odd (i : ℕ) : Odd (lowDegree i) := by
  refine ⟨lowDegree i/2,?_⟩
  unfold lowDegree
  split_ifs <;> omega

lemma lowDegree_index {n : ℕ} (hn : 11 ≤ n) (he : n%8=3 ∨ n%8=5) :
    ∃ i < 6526, lowDegree i = n ∨ 26112 ≤ n := by
  by_cases hhigh : 26112 ≤ n
  · exact ⟨0,by decide,Or.inr hhigh⟩
  · cases he with
    | inl he => exact ⟨2*(n/8-1),by omega,Or.inl (by simp [lowDegree];omega)⟩
    | inr he => exact ⟨2*(n/8-1)+1,by omega,Or.inl (by simp [lowDegree];omega)⟩

private def checkRecords : ℕ → List LowRecord → Bool
  | _, [] => true
  | i, d::rest => d.OK (lowDegree i) && checkRecords (i+1) rest

lemma get_checked_record {base : ℕ} {ds : List LowRecord} (h : checkRecords base ds = true)
    (j : ℕ) (hj : j < ds.length) : ds[j].OK (lowDegree (base+j)) = true := by
  induction ds generalizing base j with
  | nil => simp at hj
  | cons d ds ih =>
    simp only [checkRecords,Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hj' : j < ds.length := by simpa using hj
      have hd := ih h.2 j hj'
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hd

end OMA.A115257Cubic

/- Reconstruct interval records from two compact dyadic endpoints. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

private structure RawLow where
  lower : ℕ
  width : ℕ
  depth : ℕ

private def RawLow.record (n : ℕ) (d : RawLow) : LowRecord :=
  let l := d.lower
  let r := l+d.width
  let U := 16*cubicScale^2
  let a := U/r
  let b := (U+l-1)/l
  ⟨l*2^97,r*2^97,a,b,(a+b)/2,
    if n<127 then ⟨0,0⟩ else approxCoeff (n+1) anchor128,d.depth⟩

private def checkRawRecords : ℕ → List RawLow → Bool
  | _, [] => true
  | i, d::rest => (d.record (lowDegree i)).OK (lowDegree i) && checkRawRecords (i+1) rest

lemma get_checked_raw_record {base : ℕ} {ds : List RawLow} (h : checkRawRecords base ds = true)
    (j : ℕ) (hj : j < ds.length) :
    (ds[j].record (lowDegree (base+j))).OK (lowDegree (base+j)) = true := by
  induction ds generalizing base j with
  | nil => simp at hj
  | cons d ds ih =>
    simp only [checkRawRecords,Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hj' : j < ds.length := by simpa using hj
      have hh := ih h.2 j hj'
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hh

end OMA.A115257Cubic

namespace OMA.A115257Cubic

private def lowRows0 : List RawLow := [
 ⟨16512266134718838880,96,0⟩,⟨15497186134277061088,112,0⟩,⟨13702804538549967888,96,0⟩,
 ⟨13325173418410432720,100,0⟩,⟨12515308233201324160,112,0⟩,⟨12316587817718933872,100,0⟩,
 ⟨11850382370863582688,112,0⟩,⟨11726879292269474320,112,0⟩,⟨11421705884595714320,112,0⟩,
 ⟨11337060969532425504,128,0⟩,⟨11120714931358287832,118,0⟩,⟨11058841764229553600,128,0⟩,
 ⟨10896895507391676370,118,0⟩,⟨10849556224184996016,112,0⟩,⟨10723448467601697376,128,0⟩,
 ⟨10685975838902558008,136,0⟩,⟨10584786820679456096,128,0⟩,⟨10554332859693330176,128,0⟩,
 ⟨10471204399308826976,128,0⟩,⟨10445929471670287712,136,0⟩,⟨10376329491933022208,136,0⟩,
 ⟨10354990533023074304,136,0⟩,⟨10295799549543788064,128,0⟩,⟨10277525309250902336,160,0⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows0_checked : checkRawRecords 0 lowRows0 = true := by decide +kernel

private def lowRows24 : List RawLow := [
 ⟨10226523227711519488,160,0⟩,⟨10210684269952458048,160,0⟩,⟨10166246413870240448,160,0⟩,
 ⟨10152376248729128000,160,0⟩,⟨10113285243323911360,160,0⟩,⟨10101030529299855392,160,0⟩,
 ⟨10066355497614598651,71,11⟩,⟨10055443512293496136,72,11⟩,⟨10024460004808808428,72,9⟩,
 ⟨10014676764958501916,73,9⟩,⟨9986812215379758587,71,9⟩,⟨9977987380561834540,73,9⟩,
 ⟨9952783050611090198,71,9⟩,⟨9944779271614553664,72,9⟩,⟨9921863134177479159,71,9⟩,
 ⟨9914568387265156643,70,9⟩,⟨9893635438343335275,70,9⟩,⟨9886957410029292239,71,9⟩,
 ⟨9867755132720537858,71,9⟩,⟨9861617040855129894,71,9⟩,⟨9843934510059128788,72,9⟩,
 ⟨9838271949014923011,70,9⟩,⟨9821931552793809786,71,9⟩,⟨9816690080668430314,71,9⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows24_checked : checkRawRecords 24 lowRows24 = true := by decide +kernel

private def lowRows48 : List RawLow := [
 ⟨9801541151309878776,72,9⟩,⟨9796674422665747788,72,9⟩,⟨9782588281098611751,71,9⟩,
 ⟨9778056586165585672,72,9⟩,⟨9764922645830321520,72,9⟩,⟨9760691756272216162,71,9⟩,
 ⟨9748414430530678215,71,9⟩,⟨9744454679041458755,71,9⟩,⟨9732950904648500690,70,9⟩,
 ⟨9729236444759443818,71,9⟩,⟨9718433682401121334,70,9⟩,⟨9714941888515180199,71,9⟩,
 ⟨9704776496215288320,70,9⟩,⟨9701487473733268996,72,9⟩,⟨9691903374208433499,70,9⟩,
 ⟨9688799556808233788,72,9⟩,⟨9679747138423041975,70,9⟩,⟨9676812954869350359,70,9⟩,
 ⟨9668248159630283342,71,9⟩,⟨9665469756459026836,72,9⟩,⟨9657353318822169771,70,9⟩,
 ⟨9654718328232167204,70,9⟩,⟨9647015136319894292,70,9⟩,⟨9644512480875099559,71,9⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows48_checked : checkRawRecords 48 lowRows48 = true := by decide +kernel

private def lowRows72 : List RawLow := [
 ⟨9637191037664600800,70,9⟩,⟨9634810765150569524,72,9⟩,⟨9627842731787957135,70,9⟩,
 ⟨9625575874910220928,70,9⟩,⟨9618935681862606410,70,7⟩,⟨9616774138520373718,70,7⟩,
 ⟨9610438653056674034,70,7⟩,⟨9608375083744590779,71,7⟩,⟨9602323324419738175,71,7⟩,
 ⟨9600351063956599244,70,7⟩,⟨9594563954501523711,70,7⟩,⟨9592676935797611164,72,7⟩,
 ⟨9587137092192474744,72,7⟩,⟨9585329780176554320,72,7⟩,⟨9580021325785529920,72,7⟩,
 ⟨9578288659941167116,70,7⟩,⟨9573197064473131428,72,7⟩,⟨9571534408699225683,70,7⟩,
 ⟨9566646347475697174,71,7⟩,⟨9565049446201297926,70,7⟩,⟨9560352676795965831,70,7⟩,
 ⟨9558817616454829530,70,7⟩,⟨9554300870245367316,70,7⟩,⟨9552824045359354440,70,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows72_checked : checkRawRecords 72 lowRows72 = true := by decide +kernel

private def lowRows96 : List RawLow := [
 ⟨9548476931923174255,71,7⟩,⟨9547055015161741152,70,7⟩,⟨9542867937769622010,70,7⟩,
 ⟨9541497853450267711,70,7⟩,⟨9537461934178550408,72,7⟩,⟨9536140834754035140,72,7⟩,
 ⟨9532247847957762662,70,7⟩,⟨9530973093103323850,70,7⟩,⟨9527215406177636122,71,7⟩,
 ⟨9525984544147765812,70,7⟩,⟨9522355064659690730,70,7⟩,⟨9521165815631292522,70,7⟩,
 ⟨9517657944034164880,72,7⟩,⟨9516508185192679836,72,7⟩,⟨9513115772445089506,70,7⟩,
 ⟨9512003524603764778,70,7⟩,⟨9508720834107690702,70,7⟩,⟨9507644249678614666,70,7⟩,
 ⟨9504465923030096150,71,7⟩,⟨9503423275189798436,72,7⟩,⟨9500344301302462088,70,7⟩,
 ⟨9499333974215479322,70,7⟩,⟨9496349661434392187,70,7⟩,⟨9495370141415808326,70,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows96_checked : checkRawRecords 96 lowRows96 = true := by decide +kernel

private def lowRows120 : List RawLow := [
 ⟨9492476092288040388,70,7⟩,⟨9491525959801100907,70,7⟩,⟨9488718048211354002,70,7⟩,
 ⟨9487795970609220108,72,7⟩,⟨9485070321024994032,70,7⟩,⟨9484175045956874022,70,7⟩,
 ⟨9481528014558790552,72,7⟩,⟨9480658363970332922,70,7⟩,⟨9478086521470172534,70,7⟩,
 ⟨9477241386136357299,70,7⟩,⟨9474741502108707008,72,7⟩,⟨9473919836644718663,70,7⟩,
 ⟨9471488865218407564,70,7⟩,⟨9470689683520275448,72,7⟩,⟨9468324750293428636,70,7⟩,
 ⟨9467547121365713358,70,7⟩,⟨9465245511423657522,70,7⟩,⟨9464488555556259440,70,7⟩,
 ⟨9462247702484979616,72,7⟩,⟨9461510587745344002,70,7⟩,⟨9459328063544987864,70,7⟩,
 ⟨9458610002555663090,71,7⟩,⟨9456483508368944003,70,7⟩,⟨9455783755343684011,70,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows120_checked : checkRawRecords 120 lowRows120 = true := by decide +kernel

private def lowRows144 : List RawLow := [
 ⟨9453711112923140304,72,7⟩,⟨9453028960937589974,70,7⟩,⟨9451008104783680899,71,7⟩,
 ⟨9450342883259194042,70,7⟩,⟨9448371853368294142,70,7⟩,⟨9447722925749652039,70,7⟩,
 ⟨9445799860917266683,70,7⟩,⟨9445166622527028087,70,7⟩,⟨9443289754157097979,70,7⟩,
 ⟨9442671630211051486,70,7⟩,⟨9440839276587133138,70,7⟩,⟨9440235720356867652,70,7⟩,
 ⟨9438446281335347660,70,7⟩,⟨9437856772445330432,70,7⟩,⟨9436108724534721132,72,7⟩,
 ⟨9435532767382496291,70,7⟩,⟨9433824659176327260,70,7⟩,⟨9433261781465539056,72,7⟩,
 ⟨9431592229399453410,70,7⟩,⟨9431041980776373175,70,7⟩,⟨9429409665182803796,70,7⟩,
 ⟨9428871615967911560,70,7⟩,⟨9427275277404188498,70,7⟩,⟨9426749017411141364,72,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows144_checked : checkRawRecords 144 lowRows144 = true := by decide +kernel

private def lowRows168 : List RawLow := [
 ⟨9425187453239101168,70,7⟩,⟨9424672590674121112,72,7⟩,⟨9423144651871281083,70,7⟩,
 ⟨9422640812306624138,70,7⟩,⟨9421145400490774943,70,7⟩,⟨9420652225906509687,70,7⟩,
 ⟨9419188290557191042,70,7⟩,⟨9418705438446023888,70,7⟩,⟨9417271974307799748,72,7⟩,
 ⟨9416799116838143972,72,7⟩,⟨9415395161491903342,70,7⟩,⟨9414931984724803504,70,7⟩,
 ⟨9413556616314495788,72,7⟩,⟨9413102819470394007,71,7⟩,⟨9411755154573677418,70,7⟩,
 ⟨9411310449345347008,70,7⟩,⟨9409989640977596740,70,7⟩,⟨9409553750885875876,72,7⟩,
 ⟨9408258986627876252,70,7⟩,⟨9407831646417112828,72,7⟩,⟨9406562146657553667,70,7⟩,
 ⟨9406143101727925279,70,7⟩,⟨9404898118012545754,70,7⟩,⟨9404487123886648483,70,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows168_checked : checkRawRecords 168 lowRows168 = true := by decide +kernel

private def lowRows192 : List RawLow := [
 ⟨9403265937366529034,70,7⟩,⟨9402862759187837648,72,7⟩,⟨9401664679159938712,72,7⟩,
 ⟨9401269091220931154,70,7⟩,⟨9400093453754522432,70,7⟩,⟨9399705239052434838,70,7⟩,
 ⟨9398551405695555724,72,7⟩,⟨9398170355513892504,72,7⟩,⟨9397037712074437848,70,7⟩,
 ⟨9396663625588505691,70,7⟩,⟨9395551580984945424,70,7⟩,⟨9395184264889812234,70,7⟩,
 ⟨9394092250066932307,70,7⟩,⟨9393731518226332815,70,7⟩,⟨9392658985131731630,70,7⟩,
 ⟨9392304658246552044,70,7⟩,⟨9391251078863944268,72,7⟩,⟨9390902984159019686,70,7⟩,
 ⟨9389867849594690575,70,7⟩,⟨9389525820522741844,70,7⟩,⟨9388508640141762434,70,7⟩,
 ⟨9388172516103384520,72,7⟩,⟨9387172816712443510,70,7⟩,⟨9386842442791135807,70,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows192_checked : checkRawRecords 192 lowRows192 = true := by decide +kernel

private def lowRows216 : List RawLow := [
 ⟨9385859767865069514,70,7⟩,⟨9385534994576370651,70,7⟩,⟨9384568903525679930,70,7⟩,
 ⟨9384249586579535991,71,7⟩,⟨9383299654056370042,70,7⟩,⟨9382985654131926176,70,7⟩,
 ⟨9382051469372189108,70,7⟩,⟨9381742651904250848,70,7⟩,⟨9380823818103649166,70,7⟩,
 ⟨9380520053080111706,70,7⟩,⟨9379616186802110540,70,7⟩,⟨9379317348571702148,72,7⟩,
 ⟨9378428079185496298,71,7⟩,⟨9378134046275226332,70,7⟩,⟨9377259015421959884,72,7⟩,
 ⟨9376969670363702782,70,7⟩,⟨9376108531449289174,70,7⟩,⟨9375823760614973679,70,7⟩,
 ⟨9374976178327977308,70,7⟩,⟨9374695871772885188,72,7⟩,⟨9373861521626026864,70,7⟩,
 ⟨9373585572939737870,70,7⟩,⟨9372764140833680108,70,7⟩,⟨9372492446998229942,70,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows216_checked : checkRawRecords 216 lowRows216 = true := by decide +kernel

private def lowRows240 : List RawLow := [
 ⟨9371683628806385016,70,7⟩,⟨9371416090061231060,70,7⟩,⟨9370619591234415314,70,7⟩,
 ⟨9370356110947830644,70,7⟩,⟨9369571646137663434,70,7⟩,⟨9369312130684203780,70,7⟩,
 ⟨9368539423384218908,70,7⟩,⟨9368283782027929484,72,7⟩,⟨9367522564231431578,70,7⟩,
 ⟨9367270709014481516,70,7⟩,⟨9366520720888239919,70,7⟩,⟨9366272566524691315,70,7⟩,
 ⟨9365533556097619950,70,7⟩,⟨9365289019872056556,70,7⟩,⟨9364560742738080268,70,7⟩,
 ⟨9364319744408837560,72,7⟩,⟨9363601963443193952,72,7⟩,⟨9363364425149947964,70,7⟩,
 ⟨9362656910238218952,72,7⟩,⟨9362422756413705742,70,7⟩,⟨9361725284192915208,70,7⟩,
 ⟨9361494441478566479,71,7⟩,⟨9360806795089719726,70,7⟩,⟨9360579192255012736,72,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows240_checked : checkRawRecords 240 lowRows240 = true := by decide +kernel

private def lowRows264 : List RawLow := [
 ⟨9359901161106490234,70,7⟩,⟨9359676728971821968,70,7⟩,⟨9359008108513074130,70,7⟩,
 ⟨9358786779875980795,70,7⟩,⟨9358127371381002640,70,7⟩,⟨9357909080945555855,70,7⟩,
 ⟨9357258691305650394,70,7⟩,⟨9357043375614871107,70,7⟩,⟨9356401817140238346,70,7⟩,
 ⟨9356189414511378584,70,7⟩,⟨9355556504741093288,70,7⟩,⟨9355346955203644306,70,7⟩,
 ⟨9354722516723610312,72,7⟩,⟨9354515761959903632,70,7⟩,⟨9353899622228395492,70,7⟩,
 ⟨9353695605516670766,70,7⟩,⟨9353087596697095138,70,7⟩,⟨9352886262856915772,72,7⟩,
 ⟨9352286221657445248,72,7⟩,⟨9352087516997349208,70,7⟩,⟨9351495284517100246,70,7⟩,
 ⟨9351299156784379642,70,7⟩,⟨9350714578365824154,70,7⟩,⟨9350520976698332996,70,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows264_checked : checkRawRecords 264 lowRows264 = true := by decide +kernel

private def lowRows288 : List RawLow := [
 ⟨9349943901785649878,70,7⟩,⟨9349752776665544716,72,7⟩,⟨9349183058668633371,70,7⟩,
 ⟨9348994361877956728,70,7⟩,⟨9348431858041849427,70,7⟩,⟨9348245542619870634,70,7⟩,
 ⟨9347690113899294483,70,7⟩,⟨9347506134101527095,70,7⟩,⟨9346957645040379464,70,7⟩,
 ⟨9346775956299198598,70,7⟩,⟨9346234274914712212,70,7⟩,⟨9346054833801499196,70,7⟩,
 ⟨9345519831472884670,70,7⟩,⟨9345342595661630114,70,7⟩,⟨9344814147022994655,70,7⟩,
 ⟨9344639075255294592,70,7⟩,⟨9344117058092645902,70,7⟩,⟨9343944110144028990,70,7⟩,
 ⟨9343428405296183084,70,7⟩,⟨9343257541943710004,70,7⟩,⟨9342748033206930854,70,7⟩,
 ⟨9342579216198009990,70,7⟩,⟨9342075790234217498,70,7⟩,⟨9341908982256583795,70,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows288_checked : checkRawRecords 288 lowRows288 = true := by decide +kernel

private def lowRows312 : List RawLow := [
 ⟨9341411528504974803,70,7⟩,⟨9341246693157781326,70,7⟩,⟨9340755103749716022,70,7⟩,
 ⟨9340592205515690256,72,7⟩,⟨9340106375192703630,70,7⟩,⟨9339945379411322892,72,7⟩,
 ⟨9339465205446127764,72,7⟩,⟨9339306078287770322,70,7⟩,⟨9338831460408124950,70,7⟩,
 ⟨9338674168849155578,70,7⟩,⟨9338205009164474996,70,7⟩,⟨9338049520963225660,70,7⟩,
 ⟨9337585723893821687,70,7⟩,⟨9337432007567429936,70,7⟩,⟨9336973479776270334,70,7⟩,
 ⟨9336821504578339762,70,7⟩,⟨9336368154905222164,70,7⟩,⟨9336217890804270992,72,7⟩,
 ⟨9335769630202312188,72,7⟩,⟨9335621047860977631,70,7⟩,⟨9335177789335323431,70,7⟩,
 ⟨9335030860090290968,70,7⟩,⟨9334592518638956314,70,7⟩,⟨9334447214481584508,70,7⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows312_checked : checkRawRecords 312 lowRows312 = true := by decide +kernel

private def lowRows336 : List RawLow := [
 ⟨9334013707038337654,70,5⟩,⟨9333870000595950418,70,5⟩,⟨9333441245975159012,70,5⟩,
 ⟨9333299110492978607,70,5⟩,⟨9332875029336339211,70,5⟩,⟨9332734438660034408,72,5⟩,
 ⟨9332314953385110644,70,5⟩,⟨9332175881943935694,70,5⟩,⟨9331760916694433510,70,5⟩,
 ⟨9331623339484934618,70,5⟩,⟨9331212820082646464,72,5⟩,⟨9331076712652913560,72,5⟩,
 ⟨9330670566551266246,70,5⟩,⟨9330535904985708800,72,5⟩,⟨9330134061224852754,70,5⟩,
 ⟨9330000822129479340,70,5⟩,⟨9329603211292859742,70,5⟩,⟨9329471371781041940,70,5⟩,
 ⟨9329077925953394812,70,5⟩,⟨9328947463632096912,72,5⟩,⟨9328558116358815718,70,5⟩,
 ⟨9328429009315272480,70,5⟩,⟨9328043695563093202,70,5⟩,⟨9327915922351918688,72,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows336_checked : checkRawRecords 336 lowRows336 = true := by decide +kernel

private def lowRows360 : List RawLow := [
 ⟨9327534578470873580,70,5⟩,⟨9327408118101584842,70,5⟩,⟨9327030681788177172,72,5⟩,
 ⟨9326905513713117231,70,5⟩,⟨9326531923974671424,72,5⟩,⟨9326408028077316680,70,5⟩,
 ⟨9326038225197460164,70,5⟩,⟨9325915581781097980,70,5⟩,⟨9325549507286332910,70,5⟩,
 ⟨9325428097063095736,70,5⟩,⟨9325065693690420544,70,5⟩,⟨9324945497770663492,70,5⟩,
 ⟨9324586709436205856,72,5⟩,⟨9324467709318215218,70,5⟩,⟨9324112481086839684,72,5⟩,
 ⟨9323994658646860371,70,5⟩,⟨9323642936702715342,71,5⟩,⟨9323526274185285762,70,5⟩,
 ⟨9323178005803256062,70,5⟩,⟨9323062485811839372,70,5⟩,⟨9322717619329871962,70,5⟩,
 ⟨9322603224817773128,70,5⟩,⟨9322261709610044864,70,5⟩,⟨9322148423871603372,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows360_checked : checkRawRecords 360 lowRows360 = true := by decide +kernel

private def lowRows384 : List RawLow := [
 ⟨9321810210322500990,70,5⟩,⟨9321698016984549466,70,5⟩,⟨9321363056463433136,70,5⟩,
 ⟨9321251939477012524,70,5⟩,⟨9320920184313735516,70,5⟩,⟨9320810127946057844,70,5⟩,
 ⟨9320481531407215912,70,5⟩,⟨9320372520233866026,70,5⟩,⟨9320047036499751180,72,5⟩,
 ⟨9319939055397119166,70,5⟩,⟨9319616639539353502,70,5⟩,⟨9319509673677289858,70,5⟩,
 ⟨9319190281637116074,70,5⟩,⟨9319084316471801994,70,5⟩,⟨9318767905039008136,70,5⟩,
 ⟨9318662926306033559,70,5⟩,⟨9318349453098490416,70,5⟩,⟨9318245446806132796,72,5⟩,
 ⟨9317934870249923202,70,5⟩,⟨9317831822672620224,70,5⟩,⟨9317524101982740312,72,5⟩,
 ⟨9317421999654750018,70,5⟩,⟨9317117094816363282,70,5⟩,⟨9317015924525605360,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows384_checked : checkRawRecords 384 lowRows384 = true := by decide +kernel

private def lowRows408 : List RawLow := [
 ⟨9316713796275831032,70,5⟩,⟨9316613545057903223,70,5⟩,⟨9316314154868121272,70,5⟩,
 ⟨9316214810000485107,70,5⟩,⟨9315918120059140751,70,5⟩,⟨9315819669055471020,70,5⟩,
 ⟨9315525642251362352,72,5⟩,⟨9315428072856054950,70,5⟩,⟨9315136672762087852,72,5⟩,
 ⟨9315039972944920814,70,5⟩,⟨9314751163802315938,70,5⟩,⟨9314655321753258710,70,5⟩,
 ⟨9314369068456195872,72,5⟩,⟨9314274072580362000,70,5⟩,⟨9313990340661047884,70,5⟩,
 ⟨9313896179573786502,70,5⟩,⟨9313614935187932056,70,5⟩,⟨9313521597710053760,72,5⟩,
 ⟨9313242807622748216,70,5⟩,⟨9313150282775880994,70,5⟩,⟨9312873914347849860,72,5⟩,
 ⟨9312782191349920980,70,5⟩,⟨9312508212524155882,70,5⟩,⟨9312417280784995744,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows408_checked : checkRawRecords 408 lowRows408 = true := by decide +kernel

private def lowRows432 : List RawLow := [
 ⟨9312145660073744350,70,5⟩,⟨9312055509190808474,70,5⟩,⟨9311786215662913244,70,5⟩,
 ⟨9311696835417118687,70,5⟩,⟨9311429838685693522,70,5⟩,⟨9311341219037366166,70,5⟩,
 ⟨9311076489247800460,70,5⟩,⟨9310988620332729720,70,5⟩,⟨9310726128151009680,70,5⟩,
 ⟨9310639000276607328,72,5⟩,⟨9310378716877944776,70,5⟩,⟨9310292320519504674,70,5⟩,
 ⟨9310034217577263912,72,5⟩,⟨9309948543374319550,70,5⟩,⟨9309692593049233176,70,5⟩,
 ⟨9309607631802010060,72,5⟩,⟨9309353806731674944,70,5⟩,⟨9309269549397634946,70,5⟩,
 ⟨9309017822686279882,70,5⟩,⟨9308934260376754760,70,5⟩,⟨9308684605585271636,70,5⟩,
 ⟨9308601729562183066,70,5⟩,⟨9308354120698413594,70,5⟩,⟨9308271922371077104,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows432_checked : checkRawRecords 432 lowRows432 = true := by decide +kernel

private def lowRows456 : List RawLow := [
 ⟨9308026333880347516,72,5⟩,⟨9307944804802357832,72,5⟩,⟨9307701211558254148,70,5⟩,
 ⟨9307620343424449534,70,5⟩,⟨9307378720719826270,70,5⟩,⟨9307298505363329515,70,5⟩,
 ⟨9307058828901544967,70,5⟩,⟨9306979258290878790,70,5⟩,⟨9306741504177250214,70,5⟩,
 ⟨9306662570413524872,70,5⟩,⟨9306426715146997152,72,5⟩,⟨9306348410461168172,70,5⟩,
 ⟨9306114430926189746,70,5⟩,⟨9306036747676383730,70,5⟩,⟨9305804621134983770,70,5⟩,
 ⟨9305727551803890304,70,5⟩,⟨9305497255887951340,72,5⟩,⟨9305420793080279112,72,5⟩,
 ⟨9305192305783999475,70,5⟩,⟨9305116442223994744,72,5⟩,⟨9304889741896535396,72,5⟩,
 ⟨9304814470425561046,70,5⟩,⟨9304589535763871550,70,5⟩,⟨9304514849338044987,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows456_checked : checkRawRecords 456 lowRows456 = true := by decide +kernel

private def lowRows480 : List RawLow := [
 ⟨9304291659379863508,70,5⟩,⟨9304217551067751760,72,5⟩,⟨9303996085184774194,70,5⟩,
 ⟨9303922548165144574,70,5⟩,⟨9303702786056358036,70,5⟩,⟨9303629813615982810,70,5⟩,
 ⟨9303411735301158875,70,5⟩,⟨9303339320832672439,70,5⟩,⟨9303122906646015660,70,5⟩,
 ⟨9303051043645822751,70,5⟩,⟨9302836274229770150,70,5⟩,⟨9302764956296003675,70,5⟩,
 ⟨9302551812595171024,70,5⟩,⟨9302481033425698126,70,5⟩,⟨9302269496680968950,70,5⟩,
 ⟨9302199250071444008,72,5⟩,⟨9301989301814197404,70,5⟩,⟨9301919581656160656,70,5⟩,
 ⟨9301711203702634119,70,5⟩,⟨9301642003981654662,70,5⟩,⟨9301435178427438248,70,5⟩,
 ⟨9301366493221300227,70,5⟩,⟨9301161202435958466,70,5⟩,⟨9301093025912889264,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows480_checked : checkRawRecords 480 lowRows480 = true := by decide +kernel

private def lowRows504 : List RawLow := [
 ⟨9300889252534707384,72,5⟩,⟨9300821578951646679,70,5⟩,⟨9300619305882497796,70,5⟩,
 ⟨9300552129583406392,72,5⟩,⟨9300351339983736384,70,5⟩,⟨9300284655397943766,70,5⟩,
 ⟨9300085332681870734,70,5⟩,⟨9300019134322460266,70,5⟩,⟨9299821262152985496,70,5⟩,
 ⟨9299755544615216319,70,5⟩,⟨9299559106899543799,70,5⟩,⟨9299493864859308416,72,5⟩,
 ⟨9299298845744270031,70,5⟩,⟨9299234073956586664,70,5⟩,⟨9299040457824170298,70,5⟩,
 ⟨9298976151121709074,70,5⟩,⟨9298783922584686920,70,5⟩,⟨9298720075876329039,70,5⟩,
 ⟨9298529219773983482,70,5⟩,⟨9298465828043412468,70,5⟩,⟨9298276329437357020,72,5⟩,
 ⟨9298213387741681255,70,5⟩,⟨9298025231911774074,70,5⟩,⟨9297962735380179772,72,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows504_checked : checkRawRecords 504 lowRows504 = true := by decide +kernel

private def lowRows528 : List RawLow := [
 ⟨9297775907820527364,70,5⟩,⟨9297713851652961240,72,5⟩,⟨9297528338068010030,70,5⟩,
 ⟨9297466717533890864,70,5⟩,⟨9297282503834604388,72,5⟩,⟨9297221314271562758,70,5⟩,
 ⟨9297038386571682284,70,5⟩,⟨9296977623384327763,70,5⟩,⟨9296795967996714204,70,5⟩,
 ⟨9296735626655429310,70,5⟩,⟨9296555230088484402,70,5⟩,⟨9296495306128244618,70,5⟩,
 ⟨9296316155082409319,70,5⟩,⟨9296256644101628544,70,5⟩,⟨9296078725465956752,70,5⟩,
 ⟨9296019623125357522,70,5⟩,⟨9295842923974163188,70,5⟩,⟨9295784225995671075,70,5⟩,
 ⟨9295608733585246898,70,5⟩,⟨9295550435750908452,70,5⟩,⟨9295376137516314366,70,5⟩,
 ⟨9295318235667238040,72,5⟩,⟨9295145119219157770,70,5⟩,⟨9295087609254477251,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows528_checked : checkRawRecords 528 lowRows528 = true := by decide +kernel

private def lowRows552 : List RawLow := [
 ⟨9294915662376141238,70,5⟩,⟨9294858540252000622,70,5⟩,⟨9294687750896173708,70,5⟩,
 ⟨9294631012624733998,70,5⟩,⟨9294461368910766255,70,5⟩,⟨9294405010559232646,70,5⟩,
 ⟨9294236500770171831,70,5⟩,⟨9294180518459841288,70,5⟩,⟨9294013131039605394,70,5⟩,
 ⟨9293957520944934016,70,5⟩,⟨9293791244495542490,70,5⟩,⟨9293736002843232182,70,5⟩,
 ⟨9293570826122094374,70,5⟩,⟨9293515949190198376,72,5⟩,⟨9293351861107457828,70,5⟩,
 ⟨9293297345224504634,70,5⟩,⟨9293134334840437899,70,5⟩,⟨9293080176384573115,70,5⟩,
 ⟨9292918232907041772,70,5⟩,⟨9292864428305187514,70,5⟩,⟨9292703541087142123,70,5⟩,
 ⟨9292650086814173506,70,5⟩,⟨9292490245351208268,70,5⟩,⟨9292437137929146606,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows552_checked : checkRawRecords 552 lowRows552 = true := by decide +kernel

private def lowRows576 : List RawLow := [
 ⟨9292278331857103516,72,5⟩,⟨9292225567854325814,70,5⟩,⟨9292067786946947164,70,5⟩,
 ⟨9292015362977411536,70,5⟩,⟨9291858597144039592,72,5⟩,⟨9291806509866526231,70,5⟩,
 ⟨9291650749149849012,70,5⟩,⟨9291598995267216328,70,5⟩,⟨9291444229841058396,72,5⟩,
 ⟨9291392806099513994,70,5⟩,⟨9291239026266671206,70,5⟩,⟨9291187929455057340,72,5⟩,
 ⟨9291035125645174536,72,5⟩,⟨9290984352594267716,72,5⟩,⟨9290832515361758368,72,5⟩,
 ⟨9290782062943582782,70,5⟩,⟨9290631182965589616,72,5⟩,⟨9290581048092744056,72,5⟩,
 ⟨9290431116167139724,70,5⟩,⟨9290381295792137708,72,5⟩,⟨9290232302835564570,70,5⟩,
 ⟨9290182793950187356,70,5⟩,⟨9290034730996135502,70,5⟩,⟨9289985530630797690,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows576_checked : checkRawRecords 576 lowRows576 = true := by decide +kernel

private def lowRows600 : List RawLow := [
 ⟨9289838388827720328,70,5⟩,⟨9289789494050847786,70,5⟩,⟨9289643264660313131,70,5⟩,
 ⟨9289594672577732942,70,5⟩,⟨9289449346972611796,72,5⟩,⟨9289401054726953978,70,5⟩,
 ⟨9289256624389642207,70,5⟩,⟨9289208629159752916,72,5⟩,⟨9289065085680428008,70,5⟩,
 ⟨9289017384680793996,70,5⟩,⟨9288874719755704976,70,5⟩,⟨9288827310235889019,70,5⟩,
 ⟨9288685515665678946,70,5⟩,⟨9288638394909766031,70,5⟩,⟨9288497462597826371,70,5⟩,
 ⟨9288450627923880376,70,5⟩,⟨9288310549874736534,70,5⟩,⟨9288263998634267190,70,5⟩,
 ⟨9288124766951994520,72,5⟩,⟨9288078496529434408,70,5⟩,⟨9287940103416104030,70,5⟩,
 ⟨9287894111228295410,70,5⟩,⟨9287756548982449164,72,5⟩,⟨9287710832478140416,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows600_checked : checkRawRecords 600 lowRows600 = true := by decide +kernel

private def lowRows624 : List RawLow := [
 ⟨9287574093493294344,70,5⟩,⟨9287528650152645796,70,5⟩,⟨9287392726915821504,70,5⟩,
 ⟨9287347554249920472,70,5⟩,⟨9287212439340203772,70,5⟩,⟨9287167534890588582,70,5⟩,
 ⟨9287033220977714842,70,5⟩,⟨9286988582315907656,70,5⟩,⟨9286855062158873248,72,5⟩,
 ⟨9286810686885921504,70,5⟩,⟨9286677953331620818,70,5⟩,⟨9286633839077647088,70,5⟩,
 ⟨9286501885059534539,70,5⟩,⟨9286458029483294648,72,5⟩,⟨9286326848020071164,70,5⟩,
 ⟨9286283248808520358,70,5⟩,⟨9286152833002843804,70,5⟩,⟨9286109487870710824,70,5⟩,
 ⟨9285979830907929876,70,5⟩,⟨9285936737597298766,70,5⟩,⟨9285807832744209715,70,5⟩,
 ⟨9285764989024109188,70,5⟩,⟨9285636829627735202,70,5⟩,⟨9285594233293735414,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows624_checked : checkRawRecords 624 lowRows624 = true := by decide +kernel

private def lowRows648 : List RawLow := [
 ⟨9285466812780127791,70,5⟩,⟨9285424461653944366,70,5⟩,⟨9285297773527005294,70,5⟩,
 ⟨9285255665456110448,70,5⟩,⟨9285129703296436850,70,5⟩,⟨9285087836153677460,72,5⟩,
 ⟨9284962593617425454,70,5⟩,⟨9284920965300647938,70,5⟩,⟨9284796436118417506,70,5⟩,
 ⟨9284755044550099360,70,5⟩,⟨9284631222525838804,70,5⟩,⟨9284590065652726666,70,5⟩,
 ⟨9284466944662656420,72,5⟩,⟨9284426020455410526,70,5⟩,⟨9284303594446965958,70,5⟩,
 ⟨9284262900899810856,70,5⟩,⟨9284141163890603630,70,5⟩,⟨9284100699020985024,70,5⟩,
 ⟨9283979645097782688,70,5⟩,⟨9283939406946030280,72,5⟩,⟨9283819030263753664,72,5⟩,
 ⟨9283779016892749896,72,5⟩,⟨9283659311673487982,70,5⟩,⟨9283619521168342516,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows648_checked : checkRawRecords 648 lowRows648 = true := by decide +kernel

private def lowRows672 : List RawLow := [
 ⟨9283500481700384418,70,5⟩,⟨9283460912168114276,70,5⟩,⟨9283342532804997987,70,5⟩,
 ⟨9283303182374213222,70,5⟩,⟨9283185457533790775,70,5⟩,⟨9283146324354385558,70,5⟩,
 ⟨9283029248517904292,70,5⟩,⟨9282990330760753308,70,5⟩,⟨9282873898471952898,70,5⟩,
 ⟨9282835194328612946,70,5⟩,⟨9282719400192837892,72,5⟩,⟨9282680907875254594,70,5⟩,
 ⟨9282565746558581851,70,5⟩,⟨9282527464298801342,70,5⟩,⟨9282412930527182796,70,5⟩,
 ⟨9282374856577068326,70,5⟩,⟨9282260945135487824,72,5⟩,⟨9282223077766441159,70,5⟩,
 ⟨9282109783498085796,70,5⟩,⟨9282072121000773322,70,5⟩,⟨9281959438806218704,72,5⟩,
 ⟨9281921979490302148,70,5⟩,⟨9281809904326711372,72,5⟩,⟨9281772646520583044,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows672_checked : checkRawRecords 672 lowRows672 = true := by decide +kernel

private def lowRows696 : List RawLow := [
 ⟨9281661173400919100,70,5⟩,⟨9281624115451441572,70,5⟩,⟨9281513239443692926,70,5⟩,
 ⟨9281476379715943058,70,5⟩,⟨9281366095942362147,70,5⟩,⟨9281329432819379370,70,5⟩,
 ⟨9281219736455733768,72,5⟩,⟨9281183268338272560,70,5⟩,⟨9281074154613108552,72,5⟩,
 ⟨9281037879919395000,70,5⟩,⟨9280929344113313342,70,5⟩,⟨9280893261278805730,70,5⟩,
 ⟨9280785298723749348,70,5⟩,⟨9280749406200902692,70,5⟩,⟨9280642012279456096,70,5⟩,
 ⟨9280606308537490534,70,5⟩,⟨9280499478682190720,72,5⟩,⟨9280463962206863708,72,5⟩,
 ⟨9280357691899522334,70,5⟩,⟨9280322361192904550,70,5⟩,⟨9280216645963941148,70,5⟩,
 ⟨9280181499544196056,70,5⟩,⟨9280076334971982112,70,5⟩,⟨9280041371373149094,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows696_checked : checkRawRecords 696 lowRows696 = true := by decide +kernel

private def lowRows720 : List RawLow := [
 ⟨9279936753083362752,70,5⟩,⟨9279901970855143764,72,5⟩,⟨9279797894520134958,70,5⟩,
 ⟨9279763292227684628,70,5⟩,⟨9279659753565850470,70,5⟩,⟨9279625329789569568,72,5⟩,
 ⟨9279522324564739774,70,5⟩,⟨9279488077900072014,70,5⟩,⟨9279385601920904184,72,5⟩,
 ⟨9279351530978136268,70,5⟩,⟨9279249580097520852,70,5⟩,⟨9279215683501585712,70,5⟩,
 ⟨9279114253616060452,72,5⟩,⟨9279080530006343634,70,5⟩,⟨9278979617055517336,70,5⟩,
 ⟨9278946065085666450,70,5⟩,⟨9278845665051651887,70,5⟩,⟨9278812283389389084,70,5⟩,
 ⟨9278712392296244887,70,5⟩,⟨9278679179623182290,70,5⟩,⟨9278579793536363632,72,5⟩,
 ⟨9278546748547821690,70,5⟩,⟨9278447863573639627,70,5⟩,⟨9278414984978468306,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows720_checked : checkRawRecords 720 lowRows720 = true := by decide +kernel

private def lowRows744 : List RawLow := [
 ⟨9278316597263557598,70,5⟩,⟨9278283883783960392,70,5⟩,⟨9278185989514755660,70,5⟩,
 ⟨9278153439886116344,72,5⟩,⟨9278056035288336400,70,5⟩,⟨9278023648259048490,70,5⟩,
 ⟨9277926729597188702,70,5⟩,⟨9277894503928487560,70,5⟩,⟨9277798067505320104,70,5⟩,
 ⟨9277766001971117652,70,5⟩,⟨9277670044127199496,70,5⟩,⟨9277638137513921484,70,5⟩,
 ⟨9277542654627109984,70,5⟩,⟨9277510905733535778,70,5⟩,⟨9277415894218511728,70,5⟩,
 ⟨9277384301855616548,70,5⟩,⟨9277289758163414566,70,5⟩,⟨9277258321154214158,70,5⟩,
 ⟨9277164241771760271,70,5⟩,⟨9277132958951157952,70,5⟩,⟨9277039340400814246,70,5⟩,
 ⟨9277008210615450286,70,5⟩,⟨9276915049454566504,70,5⟩,⟨9276884071562669796,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows744_checked : checkRawRecords 744 lowRows744 = true := by decide +kernel

private def lowRows768 : List RawLow := [
 ⟨9276791364383141754,70,5⟩,⟨9276760537254383748,72,5⟩,⟨9276668280682218450,70,5⟩,
 ⟨9276637603197569292,70,5⟩,⟨9276545793892456623,70,5⟩,⟨9276515264944043464,70,5⟩,
 ⟨9276423899598934356,70,5⟩,⟨9276393518089901810,70,5⟩,⟨9276302593430592742,70,5⟩,
 ⟨9276272358274965430,70,5⟩,⟨9276181871059689184,72,5⟩,⟨9276151781182236347,70,5⟩,
 ⟨9276061728201258882,70,5⟩,⟨9276031782537361008,70,5⟩,⟨9275942160612584358,70,5⟩,
 ⟨9275912358108101815,70,5⟩,⟨9275823164092672908,70,5⟩,⟨9275793503703816520,70,5⟩,
 ⟨9275704734481741807,70,5⟩,⟨9275675215174945352,72,5⟩,⟨9275586867660711152,70,5⟩,
 ⟨9275557488412505756,70,5⟩,⟨9275469559550704211,70,5⟩,⟨9275440319347594588,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows768_checked : checkRawRecords 768 lowRows768 = true := by decide +kernel

private def lowRows792 : List RawLow := [
 ⟨9275352806112555142,70,5⟩,⟨9275323703950897659,70,5⟩,⟨9275236603346323956,72,5⟩,
 ⟨9275207638232206496,70,5⟩,⟨9275120947290818608,70,5⟩,⟨9275092118239942187,70,5⟩,
 ⟨9275005834023124076,70,5⟩,⟨9274977140060686194,70,5⟩,⟨9274891259658138328,70,5⟩,
 ⟨9274862699818718027,70,5⟩,⟨9274777220348115056,70,5⟩,⟨9274748793675559636,70,5⟩,
 ⟨9274663712282213040,70,5⟩,⟨9274635417829526434,70,5⟩,⟨9274550731686052064,72,5⟩,
 ⟨9274522568515284819,70,5⟩,⟨9274438274821275244,72,5⟩,⟨9274410242003416100,70,5⟩,
 ⟨9274326337985117682,70,5⟩,⟨9274298434599986702,70,5⟩,⟨9274214917509981310,70,5⟩,
 ⟨9274187142646124560,70,5⟩,⟨9274104009763015867,70,5⟩,⟨9274076362517601592,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows792_checked : checkRawRecords 792 lowRows792 = true := by decide +kernel

private def lowRows816 : List RawLow := [
 ⟨9273993611145705854,70,5⟩,⟨9273966090624422146,70,5⟩,⟨9273883718093463398,70,5⟩,
 ⟨9273856323410417324,70,5⟩,⟨9273774327075226926,70,5⟩,⟨9273747057352845090,70,5⟩,
 ⟨9273665434593065538,70,5⟩,⟨9273638288961996056,70,5⟩,⟨9273557037181788992,72,5⟩,
 ⟨9273530014780804856,70,5⟩,⟨9273449131408563220,72,5⟩,⟨9273422231384467023,70,5⟩,
 ⟨9273341713872531252,70,5⟩,⟨9273314935380061262,70,5⟩,⟨9273234781204439498,70,5⟩,
 ⟨9273208123406177048,72,5⟩,⟨9273128330066269267,70,5⟩,⟨9273101792132547452,72,5⟩,
 ⟨9273022357150873460,70,5⟩,⟨9272995938259687102,70,5⟩,⟨9272916859181618339,70,5⟩,
 ⟨9272890558518535211,70,5⟩,⟨9272811832912030288,72,5⟩,⟨9272785649670103582,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows816_checked : checkRawRecords 816 lowRows816 = true := by decide +kernel

private def lowRows840 : List RawLow := [
 ⟨9272707275125447506,70,5⟩,⟨9272681208505129508,70,5⟩,⟨9272603182634676512,72,5⟩,
 ⟨9272577231843733482,70,5⟩,⟨9272499552281653434,70,5⟩,⟨9272473716535081654,70,5⟩,
 ⟨9272396380937109952,72,5⟩,⟨9272370659457052946,70,5⟩,⟨9272293665500243876,70,5⟩,
 ⟨9272268057515910751,70,5⟩,⟨9272191402898394222,70,5⟩,⟨9272165907645979148,70,5⟩,
 ⟨9272089590086720774,70,5⟩,⟨9272064206809323558,70,5⟩,⟨9271988224047888019,70,5⟩,
 ⟨9271962951995435766,70,5⟩,⟨9271887301791753400,70,5⟩,⟨9271862140220923242,70,5⟩,
 ⟨9271786820355059818,70,5⟩,⟨9271761768529202698,70,5⟩,⟨9271686776801132320,70,5⟩,
 ⟨9271661833990197808,70,5⟩,⟨9271587168219578888,70,5⟩,⟨9271562333700041012,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows840_checked : checkRawRecords 840 lowRows840 = true := by decide +kernel

private def lowRows864 : List RawLow := [
 ⟨9271487991725995294,70,5⟩,⟨9271463264780779378,70,5⟩,⟨9271389244461673918,70,5⟩,
 ⟨9271364624380084410,70,5⟩,⟨9271290923593316514,70,5⟩,⟨9271266409670965770,70,5⟩,
 ⟨9271193026312750812,72,5⟩,⟨9271168617851488854,70,5⟩,⟨9271095549836650940,70,5⟩,
 ⟨9271071246144496140,70,5⟩,⟨9270998491406261567,70,5⟩,⟨9270974291797332266,70,5⟩,
 ⟨9270901848287125746,70,5⟩,⟨9270877752081572780,72,5⟩,⟨9270805617768816370,70,5⟩,
 ⟨9270781624292756498,70,5⟩,⟨9270709797164671199,70,5⟩,⟨9270685905750121404,72,5⟩,
 ⟨9270614383811531403,70,5⟩,⟨9270590593796344076,70,5⟩,⟨9270519375069483558,70,5⟩,
 ⟨9270495685797282528,70,5⟩,⟨9270424768321605051,70,5⟩,⟨9270401179141722464,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows864_checked : checkRawRecords 864 lowRows864 = true := by decide +kernel

private def lowRows888 : List RawLow := [
 ⟨9270330560973712836,70,5⟩,⟨9270307071241126860,70,5⟩,⟨9270236750454115492,72,5⟩,
 ⟨9270213359529388843,70,5⟩,⟨9270143334213368532,72,5⟩,⟨9270120041462587800,70,5⟩,
 ⟨9270050309724032907,70,5⟩,⟨9270027114518748682,70,5⟩,⟨9269957674480436668,70,5⟩,
 ⟨9269934576197604438,70,5⟩,⟨9269865425998439734,70,5⟩,⟨9269842424020361558,70,5⟩,
 ⟨9269773561815201706,70,5⟩,⟨9269750655529468638,70,5⟩,⟨9269682079488952700,70,5⟩,
 ⟨9269659268288387964,70,5⟩,⟨9269590976598767146,70,5⟩,⟨9269568259881370043,70,5⟩,
 ⟨9269500250744340492,70,5⟩,⟨9269477627913231028,72,5⟩,⟨9269409899545768808,72,5⟩,
 ⟨9269387370009133039,70,5⟩,⟨9269319920643331202,70,5⟩,⟨9269297483814367270,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows888_checked : checkRawRecords 888 lowRows888 = true := by decide +kernel

private def lowRows912 : List RawLow := [
 ⟨9269230311697275028,70,5⟩,⟨9269207966994139906,70,5⟩,⟨9269141070387603859,70,5⟩,
 ⟨9269118817233360758,70,5⟩,⟨9269052194413868148,72,5⟩,⟨9269030032236434606,70,5⟩,
 ⟨9268963681494958568,70,5⟩,⟨9268941609727055192,70,5⟩,⟨9268875529368901966,70,5⟩,
 ⟨9268853547448001834,70,5⟩,⟨9268787735792659926,70,5⟩,⟨9268765843160938620,72,5⟩,
 ⟨9268700298541929860,72,5⟩,⟨9268678494646216140,72,5⟩,⟨9268613215410948628,70,5⟩,
 ⟨9268591499702675718,70,5⟩,⟨9268526484212298618,70,5⟩,⟨9268504856147456114,70,5⟩,
 ⟨9268440102776716280,70,5⟩,⟨9268418561815802656,70,5⟩,⟨9268354068952903052,70,5⟩,
 ⟨9268332614560878768,70,5⟩,⟨9268268380607338658,70,5⟩,⟨9268247012253579844,72,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows912_checked : checkRawRecords 912 lowRows912 = true := by decide +kernel

private def lowRows936 : List RawLow := [
 ⟨9268183035624096738,70,5⟩,⟨9268161752782349468,70,5⟩,⟨9268098031904662778,70,5⟩,
 ⟨9268076834052997903,70,5⟩,⟨9268013367367754302,70,5⟩,⟨9267992253988522851,70,5⟩,
 ⟨9267929039949143302,70,5⟩,⟨9267908010528932436,70,5⟩,⟨9267845047601480867,70,5⟩,
 ⟨9267824101631070372,70,5⟩,⟨9267761388294123974,70,5⟩,⟨9267740525268443296,70,5⟩,
 ⟨9267678060012964428,70,5⟩,⟨9267657279431050238,70,5⟩,⟨9267595060760259892,72,5⟩,
 ⟨9267574362125214172,70,5⟩,⟨9267512388554467015,70,5⟩,⟨9267491771373415652,70,5⟩,
 ⟨9267430041430076578,70,5⟩,⟨9267409505214128480,70,5⟩,⟨9267348017437450688,70,5⟩,
 ⟨9267327561701657383,70,5⟩,⟨9267266314642661934,70,5⟩,⟨9267245938905977672,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows936_checked : checkRawRecords 936 lowRows936 = true := by decide +kernel

private def lowRows960 : List RawLow := [
 ⟨9267184931127334518,70,5⟩,⟨9267164634912576856,72,5⟩,⟨9267103864988487312,72,5⟩,
 ⟨9267083647822298178,70,5⟩,⟨9267023114338378826,70,5⟩,⟨9267002975751186047,70,5⟩,
 ⟨9266942677304354036,70,5⟩,⟨9266922616830333347,70,5⟩,⟨9266862552028693087,70,5⟩,
 ⟨9266842569205730587,70,5⟩,⟨9266782736668461804,72,5⟩,⟨9266762831038116866,70,5⟩,
 ⟨9266703229395364010,70,5⟩,⟨9266683400502832638,70,5⟩,⟨9266624028395595606,70,5⟩,
 ⟨9266604275789674232,72,5⟩,⟨9266545131869700424,70,5⟩,⟨9266525455102750138,70,5⟩,
 ⟨9266466538032427774,70,5⟩,⟨9266446936660338982,70,5⟩,⟨9266388245112591714,70,5⟩,
 ⟨9266368718694749216,70,5⟩,⟨9266310251352931992,70,5⟩,⟨9266290799452180474,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows960_checked : checkRawRecords 960 lowRows960 = true := by decide +kernel

private def lowRows984 : List RawLow := [
 ⟨9266232555009976632,72,5⟩,⟨9266213177192586571,70,5⟩,⟨9266155154353906162,70,5⟩,
 ⟨9266135850189540135,70,5⟩,⟨9266078047668419440,70,5⟩,⟨9266058816730098830,70,5⟩,
 ⟨9266001233250601075,70,5⟩,⟨9265982075114673170,70,5⟩,⟨9265924709410790404,70,5⟩,
 ⟨9265905623656895883,70,5⟩,⟨9265848474472452018,70,5⟩,⟨9265829460683492819,70,5⟩,
 ⟨9265772526772047796,70,5⟩,⟨9265753584534155366,70,5⟩,⟨9265696864658910460,70,5⟩,
 ⟨9265677993561414370,70,5⟩,⟨9265621486495118590,70,5⟩,⟨9265602686130515519,70,5⟩,
 ⟨9265546390655373107,70,5⟩,⟨9265527660619296188,70,5⟩,⟨9265471575526875196,70,5⟩,
 ⟨9265452915418063722,70,5⟩,⟨9265397039509205647,70,5⟩,⟨9265378448929475120,72,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows984_checked : checkRawRecords 984 lowRows984 = true := by decide +kernel

private def lowRows1008 : List RawLow := [
 ⟨9265322781014205594,70,5⟩,⟨9265304259568418136,70,5⟩,⟨9265248798465858644,70,5⟩,
 ⟨9265230345761893732,70,5⟩,⟨9265175090300174356,72,5⟩,⟨9265156705948899912,70,5⟩,
 ⟨9265101654965073080,70,5⟩,⟨9265083338580316878,70,5⟩,⟨9265028490920272103,70,5⟩,
 ⟨9265010242118793524,70,5⟩,⟨9264955596637173126,70,5⟩,⟨9264937415038635219,70,5⟩,
 ⟨9264882970598751014,70,5⟩,⟨9264864855825692888,70,5⟩,⟨9264810611299443828,70,5⟩,
 ⟨9264792562977253354,70,5⟩,⟨9264738517245044110,70,5⟩,⟨9264720535001930940,70,5⟩,
 ⟨9264666686952591410,70,5⟩,⟨9264648770419560300,70,5⟩,⟨9264595118950266040,70,5⟩,
 ⟨9264577267761090476,70,5⟩,⟨9264523811777284026,70,5⟩,⟨9264506025568480148,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1008_checked : checkRawRecords 1008 lowRows1008 = true := by decide +kernel

private def lowRows1032 : List RawLow := [
 ⟨9264452763983793258,70,5⟩,⟨9264435042394594083,70,5⟩,⟨9264381974130770812,70,5⟩,
 ⟨9264364316803100748,72,5⟩,⟨9264311440789921436,70,5⟩,⟨9264293847368371083,70,5⟩,
 ⟨9264241162543577175,70,5⟩,⟨9264223632675378404,70,5⟩,⟨9264171137984598128,70,5⟩,
 ⟨9264153671319599448,70,5⟩,⟨9264101365716274322,70,5⟩,⟨9264083961906916522,70,5⟩,
 ⟨9264031844352228682,70,5⟩,⟨9264014503053520740,70,5⟩,⟨9263962572516321084,70,5⟩,
 ⟨9263945293385816354,70,5⟩,⟨9263893548842553490,70,5⟩,⟨9263876331540326147,70,5⟩,
 ⟨9263824771974976132,70,5⟩,⟨9263807616163597879,70,5⟩,⟨9263756240567594736,70,5⟩,
 ⟨9263739145912111778,70,5⟩,⟨9263687953284278788,70,5⟩,⟨9263670919452189055,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1032_checked : checkRawRecords 1032 lowRows1032 = true := by decide +kernel

private def lowRows1056 : List RawLow := [
 ⟨9263619908798670804,70,5⟩,⟨9263602935459901426,70,5⟩,⟨9263552105794096616,70,5⟩,
 ⟨9263535192620981650,70,5⟩,⟨9263484542963476638,70,5⟩,⟨9263467689630735034,70,5⟩,
 ⟨9263417219009238114,70,5⟩,⟨9263400425193951935,70,5⟩,⟨9263350132643228331,70,5⟩,
 ⟨9263333398024821202,70,5⟩,⟨9263283282586628788,70,5⟩,⟨9263266606846844584,70,5⟩,
 ⟨9263216667569870298,70,5⟩,⟨9263200050392752068,72,5⟩,⟨9263150286332549028,70,5⟩,
 ⟨9263133727404418148,70,5⟩,⟨9263084137623343444,70,5⟩,⟨9263067636632778996,70,5⟩,
 ⟨9263018220199932176,70,5⟩,⟨9263001776837750550,70,5⟩,⟨9262952532828912762,70,5⟩,
 ⟨9262936146788147484,70,5⟩,⟨9262887074285721282,70,5⟩,⟨9262870745261603060,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1056_checked : checkRawRecords 1056 lowRows1056 = true := by decide +kernel

private def lowRows1080 : List RawLow := [
 ⟨9262821843354552864,70,5⟩,⟨9262805571044489847,70,5⟩,⟨9262756838828283042,70,5⟩,
 ⟨9262740622931841294,70,5⟩,⟨9262692059508389974,70,5⟩,⟨9262675899727274158,70,5⟩,
 ⟨9262627504204877490,70,5⟩,⟨9262611400242911760,70,5⟩,⟨9262563171736198968,70,5⟩,
 ⟨9262547123299308070,70,5⟩,⟨9262499060929182036,72,5⟩,⟨9262483067725372604,70,5⟩,
 ⟨9262435170618954070,70,5⟩,⟨9262419232358296130,70,5⟩,⟨9262371499648868492,72,5⟩,
 ⟨9262355616043477160,70,5⟩,⟨9262308046870431868,70,5⟩,⟨9262292217634449240,70,5⟩,
 ⟨9262244811143231759,70,5⟩,⟨9262229035992809002,70,5⟩,⟨9262181791334865360,72,5⟩,
 ⟨9262166069988144988,70,5⟩,⟨9262118986320868892,72,5⟩,⟨9262103318497967230,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1080_checked : checkRawRecords 1080 lowRows1080 = true := by decide +kernel

private def lowRows1104 : List RawLow := [
 ⟨9262056394984647736,70,5⟩,⟨9262040780407637567,70,5⟩,⟨9261994016217407312,70,5⟩,
 ⟨9261978454610300718,70,5⟩,⟨9261931848918084690,70,5⟩,⟨9261916340006816062,70,5⟩,
 ⟨9261869891993280914,70,5⟩,⟨9261854435505690150,70,5⟩,⟨9261808144357194054,70,5⟩,
 ⟨9261792740023009922,70,5⟩,⟨9261746604931552939,70,5⟩,⟨9261731252482376634,70,5⟩,
 ⟨9261685272645551606,70,5⟩,⟨9261669971814840456,70,5⟩,⟨9261624146435784424,70,5⟩,
 ⟨9261608896958835786,70,5⟩,⟨9261563225246181898,70,5⟩,⟨9261548026860117212,70,5⟩,
 ⟨9261502508027947146,70,5⟩,⟨9261487360471696154,70,5⟩,⟨9261441993739493034,70,5⟩,
 ⟨9261426896753778172,70,5⟩,⟨9261381681346379962,70,5⟩,⟨9261366634673700904,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1104_checked : checkRawRecords 1104 lowRows1104 = true := by decide +kernel

private def lowRows1128 : List RawLow := [
 ⟨9261321569821254307,70,5⟩,⟨9261306573205872676,72,5⟩,⟨9261261658143787490,70,5⟩,
 ⟨9261246711331711726,70,5⟩,⟨9261201945300615682,70,5⟩,⟨9261187048039586064,70,5⟩,
 ⟨9261142430285280128,72,5⟩,⟨9261127582324753950,70,5⟩,⟨9261083112098168092,70,5⟩,
 ⟨9261068313189304994,70,5⟩,⟨9261023989746454394,70,5⟩,⟨9261009239642101848,72,5⟩,
 ⟨9260965062244043574,70,5⟩,⟨9260950360698722510,70,5⟩,⟨9260906328611512622,70,5⟩,
 ⟨9260891675381403203,70,5⟩,⟨9260847787876054308,70,5⟩,⟨9260833182718981858,70,5⟩,
 ⟨9260789439071421092,72,5⟩,⟨9260774881746842156,72,5⟩,⟨9260731281237869600,70,5⟩,
 ⟨9260716771506858159,70,5⟩,⟨9260673313422105664,70,5⟩,⟨9260658851047339478,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1128_checked : checkRawRecords 1128 lowRows1128 = true := by decide +kernel

private def lowRows1152 : List RawLow := [
 ⟨9260615534677229928,72,5⟩,⟨9260601119422977027,70,5⟩,⟨9260557944062684008,70,5⟩,
 ⟨9260543575694789308,72,5⟩,⟨9260500540644197175,70,5⟩,⟨9260486218930069252,70,5⟩,
 ⟨9260443323493733610,70,5⟩,⟨9260429048202331579,70,5⟩,⟨9260386291689440164,70,5⟩,
 ⟨9260372062591260711,70,5⟩,⟨9260329444315594662,70,5⟩,⟨9260315261182659198,70,5⟩,
 ⟨9260272780462554715,70,5⟩,⟨9260258643068396659,70,5⟩,⟨9260216299226707052,70,5⟩,
 ⟨9260202207346359248,70,5⟩,⟨9260159999710417360,70,5⟩,⟨9260145953120399611,70,5⟩,
 ⟨9260103881021980626,70,5⟩,⟨9260089879500287358,70,5⟩,⟨9260047942275571968,70,5⟩,
 ⟨9260033985601660020,70,5⟩,⟨9259992182591197972,72,5⟩,⟨9259978270545974498,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1152_checked : checkRawRecords 1152 lowRows1152 = true := by decide +kernel

private def lowRows1176 : List RawLow := [
 ⟨9259936601094648496,70,5⟩,⟨9259922733460458994,70,5⟩,⟨9259881196917448960,70,5⟩,
 ⟨9259867373478065423,70,5⟩,⟨9259825969196813116,70,5⟩,⟨9259812189737422292,72,5⟩,
 ⟨9259770917075596279,70,5⟩,⟨9259757181382788054,70,5⟩,⟨9259716039702249016,70,5⟩,
 ⟨9259702347564004908,70,5⟩,⟨9259661336230771303,70,5⟩,⟨9259647687436453072,70,5⟩,
 ⟨9259606805820667128,70,5⟩,⟨9259593200161005494,70,5⟩,⟨9259552447636899540,70,5⟩,
 ⟨9259538884903983018,70,5⟩,⟨9259498260849846139,70,5⟩,⟨9259484740837109980,70,5⟩,
 ⟨9259444244635255010,70,5⟩,⟨9259430767137470248,70,5⟩,⟨9259390398174201074,70,5⟩,
 ⟨9259376962987463688,70,5⟩,⟨9259336720653042886,70,5⟩,⟨9259323327574763054,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1176_checked : checkRawRecords 1176 lowRows1176 = true := by decide +kernel

private def lowRows1200 : List RawLow := [
 ⟨9259283211263379832,70,5⟩,⟨9259269860092271308,70,5⟩,⟨9259229869202009758,70,5⟩,
 ⟨9259216559738079336,70,5⟩,⟨9259176693670887012,70,5⟩,⟨9259163425715424102,70,5⟩,
 ⟨9259123683877080876,70,5⟩,⟨9259110457232647178,70,5⟩,⟨9259070839032734428,70,5⟩,
 ⟨9259057653503153706,70,5⟩,⟨9259018158355023776,70,5⟩,⟨9259005013745371731,70,5⟩,
 ⟨9258965641066117704,70,5⟩,⟨9258952537182711944,70,5⟩,⟨9258913286393137696,70,5⟩,
 ⟨9258900223043527804,70,5⟩,⟨9258861093568118354,70,5⟩,⟨9258848070561076052,72,5⟩,
 ⟨9258809061827968188,70,5⟩,⟨9258796078973477594,70,5⟩,⟨9258757190414430788,70,5⟩,
 ⟨9258744247523678764,72,5⟩,⟨9258705478574046366,70,5⟩,⟨9258692575459412968,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1200_checked : checkRawRecords 1200 lowRows1200 = true := by decide +kernel

private def lowRows1224 : List RawLow := [
 ⟨9258653925558113668,72,5⟩,⟨9258641062033162675,70,5⟩,⟨9258602530622652250,70,5⟩,
 ⟨9258589706502121786,70,5⟩,⟨9258551293028365100,72,5⟩,⟨9258538508128158360,70,5⟩,
 ⟨9258500212040601648,72,5⟩,⟨9258487466177777688,70,5⟩,⟨9258449286929321090,71,5⟩,
 ⟨9258436579922085723,70,5⟩,⟨9258398516969056084,72,5⟩,⟨9258385848636752856,72,5⟩,
 ⟨9258347901438876788,70,5⟩,⟨9258335271601978038,70,5⟩,⟨9258297439622355220,70,5⟩,
 ⟨9258284848102453232,70,5⟩,⟨9258247130807529988,72,5⟩,⟨9258234577427328210,70,5⟩,
 ⟨9258196974286871316,72,5⟩,⟨9258184458870175678,70,5⟩,⟨9258146969357246424,70,5⟩,
 ⟨9258134491728956736,70,5⟩,⟨9258097115319885222,70,5⟩,⟨9258084675305986644,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1224_checked : checkRawRecords 1224 lowRows1224 = true := by decide +kernel

private def lowRows1248 : List RawLow := [
 ⟨9258047411480346332,72,5⟩,⟨9258035008907900928,70,5⟩,⟨9257997857148483428,72,5⟩,
 ⟨9257985491845621802,70,5⟩,⟨9257948451638411880,72,5⟩,⟨9257936123434324890,70,5⟩,
 ⟨9257899194268475728,72,5⟩,⟨9257886902993406268,72,5⟩,⟨9257850084361214950,70,5⟩,
 ⟨9257837829846449824,70,5⟩,⟨9257801121243333032,70,5⟩,⟨9257788903321194891,70,5⟩,
 ⟨9257752304245664862,70,5⟩,⟨9257740122749504220,70,5⟩,⟨9257703632703144888,72,5⟩,
 ⟨9257691487467332218,70,5⟩,⟨9257655105954775608,72,5⟩,⟨9257642996814693496,70,5⟩,
 ⟨9257606723343596318,70,5⟩,⟨9257594650135631703,70,5⟩,⟨9257558484216652164,70,5⟩,
 ⟨9257546446778188652,70,5⟩,⟨9257510387924963492,70,5⟩,⟨9257498386094373724,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1248_checked : checkRawRecords 1248 lowRows1248 = true := by decide +kernel

private def lowRows1272 : List RawLow := [
 ⟨9257462433823495452,70,5⟩,⟨9257450467440133560,70,5⟩,⟨9257414621271127906,70,5⟩,
 ⟨9257402690175322028,70,5⟩,⟨9257366949630625600,72,5⟩,⟨9257355053663670466,70,5⟩,
 ⟨9257319418268608610,70,5⟩,⟨9257307557272758196,70,5⟩,⟨9257272026555523062,70,5⟩,
 ⟨9257260200373983314,70,5⟩,⟨9257224773865612120,70,5⟩,⟨9257212982342533742,70,5⟩,
 ⟨9257177659576887232,70,5⟩,⟨9257165902557358538,70,5⟩,⟨9257130683071099650,70,5⟩,
 ⟨9257118960401139480,70,5⟩,⟨9257083843733712192,70,5⟩,⟨9257072155260262902,70,5⟩,
 ⟨9257037140953871279,70,5⟩,⟨9257025486524791782,70,5⟩,⟨9256990574124379210,70,5⟩,
 ⟨9256978953588438088,70,5⟩,⟨9256944142641666696,70,5⟩,⟨9256932555848535372,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1272_checked : checkRawRecords 1272 lowRows1272 = true := by decide +kernel

private def lowRows1296 : List RawLow := [
 ⟨9256897845905765646,70,5⟩,⟨9256886292706011614,70,5⟩,⟨9256851683320282182,70,5⟩,
 ⟨9256840163565362310,70,5⟩,⟨9256805654292369922,70,5⟩,⟨9256794167834623798,70,5⟩,
 ⟨9256759758232703476,70,5⟩,⟨9256748304925346828,72,5⟩,⟨9256713994555452206,70,5⟩,
 ⟨9256702574252570376,70,5⟩,⟨9256668362678254202,70,5⟩,⟨9256656975234795672,72,5⟩,
 ⟨9256622862022190500,70,5⟩,⟨9256611507293960492,70,5⟩,⟨9256577492011759526,70,5⟩,
 ⟨9256566169855413640,70,5⟩,⟨9256532252074851778,70,5⟩,⟨9256520962347889704,70,5⟩,
 ⟨9256487141642724720,70,5⟩,⟨9256475884203483992,70,5⟩,⟨9256442160149977908,70,5⟩,
 ⟨9256430934857627723,70,5⟩,⟨9256397307034528336,70,5⟩,⟨9256386113749063424,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1296_checked : checkRawRecords 1296 lowRows1296 = true := by decide +kernel

private def lowRows1320 : List RawLow := [
 ⟨9256352581737586000,70,5⟩,⟨9256341420319820548,70,5⟩,⟨9256307983703629676,70,5⟩,
 ⟨9256296854015191308,70,5⟩,⟨9256263512380382920,70,5⟩,⟨9256252414283706728,70,5⟩,
 ⟨9256219167218790268,70,5⟩,⟨9256208100577112896,70,5⟩,⟨9256174947672993658,70,5⟩,
 ⟨9256163912350347440,70,5⟩,⟨9256130853200309050,70,5⟩,⟨9256119849061516200,72,5⟩,
 ⟨9256086883261203264,72,5⟩,⟨9256075910171870111,70,5⟩,⟨9256043037319271004,70,5⟩,
 ⟨9256032095145782284,70,5⟩,⟨9255999314841212098,70,5⟩,⟨9255988403450725294,70,5⟩,
 ⟨9255955715296808928,72,5⟩,⟨9255944834557248662,70,5⟩,⟨9255912238158904072,70,5⟩,
 ⟨9255901387938956536,72,5⟩,⟨9255868882903378116,70,5⟩,⟨9255858063072485570,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1320_checked : checkRawRecords 1320 lowRows1320 = true := by decide +kernel

private def lowRows1344 : List RawLow := [
 ⟨9255825649009127684,70,5⟩,⟨9255814859437482980,72,5⟩,⟨9255782535958043647,70,5⟩,
 ⟨9255771776516584820,70,5⟩,⟨9255739543234989522,70,5⟩,⟨9255728813795394414,70,5⟩,
 ⟨9255696670327780064,70,5⟩,⟨9255685970762461000,72,5⟩,⟨9255653916727160032,70,5⟩,
 ⟨9255643246909258550,70,5⟩,⟨9255611281926783156,70,5⟩,⟨9255600641730164763,70,5⟩,
 ⟨9255568765423191268,70,5⟩,⟨9255558154722440262,70,5⟩,⟨9255526366715793626,70,5⟩,
 ⟨9255515785386207950,70,5⟩,⟨9255484085306846410,70,5⟩,⟨9255473533224432554,70,5⟩,
 ⟨9255441920701432392,72,5⟩,⟨9255431397742900340,70,5⟩,⟨9255399872407440792,70,5⟩,
 ⟨9255389378450199008,70,5⟩,⟨9255357939935547288,70,5⟩,⟨9255347474857697754,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1344_checked : checkRawRecords 1344 lowRows1344 = true := by decide +kernel

private def lowRows1368 : List RawLow := [
 ⟨9255316122799194220,70,5⟩,⟨9255305686479527506,70,5⟩,⟨9255274420514570942,70,5⟩,
 ⟨9255264012832561322,70,5⟩,⟨9255232832600594356,72,5⟩,⟨9255222453436394970,70,5⟩,
 ⟨9255191358578889608,70,5⟩,⟨9255181007813327656,70,5⟩,⟨9255149997973770942,70,5⟩,
 ⟨9255139675488342931,70,5⟩,⟨9255108750312222728,70,5⟩,⟨9255098455989089750,70,5⟩,
 ⟨9255067615123880643,70,5⟩,⟨9255057348845863692,72,5⟩,⟨9255026591941013015,70,5⟩,
 ⟨9255016353591588355,70,5⟩,⟨9254985680298502322,70,5⟩,⟨9254975469761796880,70,5⟩,
 ⟨9254944879733826851,70,5⟩,⟨9254934696894613660,70,5⟩,⟨9254904189787042510,70,5⟩,
 ⟨9254894034530736182,70,5⟩,⟨9254863610000764792,70,5⟩,⟨9254853482213417036,72,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1368_checked : checkRawRecords 1368 lowRows1368 = true := by decide +kernel

private def lowRows1392 : List RawLow := [
 ⟨9254823139920150894,70,5⟩,⟨9254813039488446071,70,5⟩,⟨9254782779092881982,70,5⟩,
 ⟨9254772705904132690,70,5⟩,⟨9254742527069145612,70,5⟩,⟨9254732481011288315,70,5⟩,
 ⟨9254702383401618287,70,5⟩,⟨9254692364363208980,72,5⟩,⟨9254662347645448174,70,5⟩,
 ⟨9254652355515658084,72,5⟩,⟨9254622419358237952,70,5⟩,⟨9254612454026849272,70,5⟩,
 ⟨9254582598100027812,70,5⟩,⟨9254572659457429472,70,5⟩,⟨9254542883433278598,70,5⟩,
 ⟨9254532971370462070,70,5⟩,⟨9254503274922855079,70,5⟩,⟨9254493389331410226,70,5⟩,
 ⟨9254463772136009378,70,5⟩,⟨9254453912908120323,70,5⟩,⟨9254424374642364516,70,5⟩,
 ⟨9254414541670805555,70,5⟩,⟨9254385082013898116,70,5⟩,⟨9254375275192029660,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1392_checked : checkRawRecords 1392 lowRows1392 = true := by decide +kernel

private def lowRows1416 : List RawLow := [
 ⟨9254345893824926216,72,5⟩,⟨9254336113046690772,72,5⟩,⟨9254306809652087248,70,5⟩,
 ⟨9254297054812005428,70,5⟩,⟨9254267829074326110,70,5⟩,⟨9254258100067492675,70,5⟩,
 ⟨9254228951672878406,70,5⟩,⟨9254219248394958343,70,5⟩,⟨9254190177031254796,70,5⟩,
 ⟨9254180499378479424,70,5⟩,⟨9254151504735225472,70,5⟩,⟨9254141852604388587,70,5⟩,
 ⟨9254112934372804776,70,5⟩,⟨9254103307661258820,70,5⟩,⟨9254074465534235932,70,5⟩,
 ⟨9254064864139888196,70,5⟩,⟨9254036097811975907,70,5⟩,⟨9254026521633284770,70,5⟩,
 ⟨9253997830800680396,70,5⟩,⟨9253988279736651584,70,5⟩,⟨9253959664097188932,70,5⟩,
 ⟨9253950138047371816,70,5⟩,⟨9253921597300510104,70,5⟩,⟨9253912096164994032,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1416_checked : checkRawRecords 1416 lowRows1416 = true := by decide +kernel

private def lowRows1440 : List RawLow := [
 ⟨9253883630011806920,72,5⟩,⟨9253874153691217564,70,5⟩,⟨9253845761834382266,70,5⟩,
 ⟨9253836310229878010,70,5⟩,⟨9253807992373664490,70,5⟩,⟨9253798565386932848,70,5⟩,
 ⟨9253770321237193112,70,5⟩,⟨9253760918770447168,72,5⟩,⟨9253732748034604632,72,5⟩,
 ⟨9253723369990579519,70,5⟩,⟨9253695272377618478,70,5⟩,⟨9253685918659567866,70,5⟩,
 ⟨9253657893880023030,70,5⟩,⟨9253648564391715668,72,5⟩,⟨9253620612157661804,70,5⟩,
 ⟨9253611306803378072,70,5⟩,⟨9253583426828419700,72,5⟩,⟨9253574145512948194,70,5⟩,
 ⟨9253546337512209400,70,5⟩,⟨9253537080140843540,70,5⟩,⟨9253509343830957840,72,5⟩,
 ⟨9253500110309492520,72,5⟩,⟨9253472445408592830,70,5⟩,⟨9253463235643321074,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1440_checked : checkRawRecords 1440 lowRows1440 = true := by decide +kernel

private def lowRows1464 : List RawLow := [
 ⟨9253435641871029736,70,5⟩,⟨9253426455768739398,70,5⟩,⟨9253398932846158311,70,5⟩,
 ⟨9253389770314128788,70,5⟩,⟨9253362317963829600,70,5⟩,⟨9253353178909828583,70,5⟩,
 ⟨9253325796855842964,72,5⟩,⟨9253316681188123208,72,5⟩,⟨9253289369155933212,70,5⟩,
 ⟨9253280276783229331,70,5⟩,⟨9253253034499757812,70,5⟩,⟨9253243965331283106,70,5⟩,
 ⟨9253216792524884238,70,5⟩,⟨9253207746470327534,70,5⟩,⟨9253180642870777384,70,5⟩,
 ⟨9253171619840299916,70,5⟩,⟨9253144585178787100,70,5⟩,⟨9253135585083019402,70,5⟩,
 ⟨9253108619092135816,70,5⟩,⟨9253099641842174646,70,5⟩,⟨9253072744255906271,70,5⟩,
 ⟨9253063789763311556,72,5⟩,⟨9253036960317029327,70,5⟩,⟨9253028028493821136,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1464_checked : checkRawRecords 1464 lowRows1464 = true := by decide +kernel

private def lowRows1488 : List RawLow := [
 ⟨9253001266924271892,72,5⟩,⟨9252992357682927428,70,5⟩,⟨9252965663728224934,70,5⟩,
 ⟨9252956776981675548,72,5⟩,⟨9252930150381291580,70,5⟩,⟨9252921286042919824,70,5⟩,
 ⟨9252894726537675324,70,5⟩,⟨9252885884521312002,70,5⟩,⟨9252859391853368316,70,5⟩,
 ⟨9252850572073289579,70,5⟩,⟨9252824145986139743,70,5⟩,⟨9252815348357064200,70,5⟩,
 ⟨9252788988595524310,70,5⟩,⟨9252780213032610154,70,5⟩,⟨9252753919342810799,70,5⟩,
 ⟨9252745165761652972,70,5⟩,⟨9252718937891030728,70,5⟩,⟨9252710206207658088,70,5⟩,
 ⟨9252684043904947086,70,5⟩,⟨9252675334035819614,70,5⟩,⟨9252649237051043172,70,5⟩,
 ⟨9252640548913049187,70,5⟩,⟨9252614516997511500,70,5⟩,⟨9252605850507964908,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1488_checked : checkRawRecords 1488 lowRows1488 = true := by decide +kernel

private def lowRows1512 : List RawLow := [
 ⟨9252579883414242812,70,5⟩,⟨9252571238490880364,72,5⟩,⟨9252545335972815160,70,5⟩,
 ⟨9252536712533793740,70,5⟩,⟨9252510874346483072,70,5⟩,⟨9252502272310377004,70,5⟩,
 ⟨9252476498210166824,70,5⟩,⟨9252467917495965195,70,5⟩,⟨9252442207240441759,70,5⟩,
 ⟨9252433647767545768,72,5⟩,⟨9252408001115527718,70,5⟩,⟨9252399462803748048,70,5⟩,
 ⟨9252373879515278542,70,5⟩,⟨9252365362284832742,70,5⟩,⟨9252339842121171650,70,5⟩,
 ⟨9252331345892681544,70,5⟩,⟨9252305888616297700,70,5⟩,⟨9252297413310786820,70,5⟩,
 ⟨9252272018685350338,70,5⟩,⟨9252263564224241366,70,5⟩,⟨9252238232014616010,70,5⟩,
 ⟨9252229798319728248,70,5⟩,⟨9252204528291963864,70,5⟩,⟨9252196115285510719,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1512_checked : checkRawRecords 1512 lowRows1512 = true := by decide +kernel

private def lowRows1536 : List RawLow := [
 ⟨9252170907206835724,70,5⟩,⟨9252162514811422214,70,5⟩,⟨9252137368450236136,70,5⟩,
 ⟨9252128996588856416,70,5⟩,⟨9252103911714722506,70,5⟩,⟨9252095560310757410,70,5⟩,
 ⟨9252070536694395290,70,5⟩,⟨9252062205671609894,70,5⟩,⟨9252037243084888278,70,5⟩,
 ⟨9252028932367429480,70,5⟩,⟨9252004030583358940,70,5⟩,⟨9251995740095753059,70,5⟩,
 ⟨9251970898888478852,70,5⟩,⟨9251962628555629244,72,5⟩,⟨9251937847700424187,70,5⟩,
 ⟨9251929597447608886,70,5⟩,⟨9251904876720866291,70,5⟩,⟨9251896646473735650,70,5⟩,
 ⟨9251871985652962310,70,5⟩,⟨9251863775337536684,70,5⟩,⟨9251839174201345906,70,5⟩,
 ⟨9251830983744013335,70,5⟩,⟨9251806442072118036,70,5⟩,⟨9251798271399631950,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1536_checked : checkRawRecords 1536 lowRows1536 = true := by decide +kernel

private def lowRows1560 : List RawLow := [
 ⟨9251773788972837798,70,5⟩,⟨9251765638012314738,70,5⟩,⟨9251741214612513347,70,5⟩,
 ⟨9251733083291430712,70,5⟩,⟨9251708718701592884,70,5⟩,⟨9251700606947786678,70,5⟩,
 ⟨9251676300951955702,70,5⟩,⟨9251668208693618316,70,5⟩,⟨9251643961076903311,70,5⟩,
 ⟨9251635888242581308,72,5⟩,⟨9251611698791150622,70,5⟩,⟨9251603645309742548,72,5⟩,
 ⟨9251579513810817196,70,5⟩,⟨9251571479611571400,70,5⟩,⟨9251547405853418562,70,5⟩,
 ⟨9251539390865931036,70,5⟩,⟨9251515374637857602,70,5⟩,⟨9251507378792069832,70,5⟩,
 ⟨9251483419884415986,70,5⟩,⟨9251475443110612832,72,5⟩,⟨9251451541314745692,70,5⟩,
 ⟨9251443583543553270,70,5⟩,⟨9251419738651860570,70,5⟩,⟨9251411799814244152,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1560_checked : checkRawRecords 1560 lowRows1560 = true := by decide +kernel

private def lowRows1584 : List RawLow := [
 ⟨9251388011620127978,70,5⟩,⟨9251380091647389914,70,5⟩,⟨9251356359945260476,72,5⟩,
 ⟨9251348458769038128,70,5⟩,⟨9251324783354307590,70,5⟩,⟨9251316900906571278,70,5⟩,
 ⟨9251293281575647616,72,5⟩,⟨9251285417788698586,70,5⟩,⟨9251261854338979516,70,5⟩,
 ⟨9251254009145447910,70,5⟩,⟨9251230501375314838,70,5⟩,⟨9251222674708157700,70,5⟩,
 ⟨9251199222416969724,70,5⟩,⟨9251191414209468999,70,5⟩,⟨9251168017197556964,70,5⟩,
 ⟨9251160227383317524,70,5⟩,⟨9251136885451978106,70,5⟩,⟨9251129113964925788,70,5⟩,
 ⟨9251105826916415630,70,5⟩,⟨9251098073690795290,70,5⟩,⟨9251074841328325180,70,5⟩,
 ⟨9251067106298698752,70,5⟩,⟨9251043928426427842,70,5⟩,⟨9251036211527672427,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1584_checked : checkRawRecords 1584 lowRows1584 = true := by decide +kernel

private def lowRows1608 : List RawLow := [
 ⟨9251013087950702492,70,5⟩,⟨9251005389118008447,70,5⟩,⟨9250982319642378192,72,5⟩,
 ⟨9250974638811247238,70,5⟩,⟨9250951623243926644,70,5⟩,⟨9250943960350169986,70,5⟩,
 ⟨9250920998499054688,72,5⟩,⟨9250913353478791160,70,5⟩,⟨9250890445152696884,70,5⟩,
 ⟨9250882817942351084,70,5⟩,⟨9250859962951008104,70,5⟩,⟨9250852353487308568,70,5⟩,
 ⟨9250829551641356220,70,5⟩,⟨9250821959861333591,70,5⟩,⟨9250799210972314816,70,5⟩,
 ⟨9250791636813300036,72,5⟩,⟨9250768940693655968,72,5⟩,⟨9250761384093278480,70,5⟩,
 ⟨9250738740556343070,70,5⟩,⟨9250731201452529027,70,5⟩,⟨9250708610312523708,70,5⟩,
 ⟨9250701088643494208,70,5⟩,⟨9250678549715522595,70,5⟩,⟨9250671045419791920,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1608_checked : checkRawRecords 1608 lowRows1608 = true := by decide +kernel

private def lowRows1632 : List RawLow := [
 ⟨9250648558519834551,70,5⟩,⟨9250641071536208415,70,5⟩,⟨9250618636481117530,70,5⟩,
 ⟨9250611166748691352,70,5⟩,⟨9250588783356185708,70,5⟩,⟨9250581330814342883,70,5⟩,
 ⟨9250558998903002604,70,5⟩,⟨9250551563491412799,70,5⟩,⟨9250529282880674270,70,5⟩,
 ⟨9250521864539291720,70,5⟩,⟨9250499635049442508,70,5⟩,⟨9250492233718504340,70,5⟩,
 ⟨9250470055170678156,70,5⟩,⟨9250462670790702706,70,5⟩,⟨9250440543006874410,70,5⟩,
 ⟨9250433175518659566,70,5⟩,⟨9250411098321640188,72,5⟩,⟨9250403747666261744,70,5⟩,
 ⟨9250381720879693566,70,5⟩,⟨9250374386998503574,70,5⟩,⟨9250352410446855222,70,5⟩,
 ⟨9250345093281480376,70,5⟩,⟨9250323166790041966,70,5⟩,⟨9250315866282381982,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1632_checked : checkRawRecords 1632 lowRows1632 = true := by decide +kernel

private def lowRows1656 : List RawLow := [
 ⟨9250293989677260291,70,5⟩,⟨9250286705769486302,70,5⟩,⟨9250264878877599974,70,5⟩,
 ⟨9250257611512152944,72,5⟩,⟨9250235834161227726,70,5⟩,⟨9250228583280816868,70,5⟩,
 ⟨9250206855299380894,70,5⟩,⟨9250199620846982090,70,5⟩,⟨9250177942064361184,70,5⟩,
 ⟨9250170723983215440,70,5⟩,⟨9250149094229528452,72,5⟩,⟨9250141892463140346,70,5⟩,
 ⟨9250120311569294535,70,5⟩,⟨9250113126061430674,70,5⟩,⟨9250091593859117104,70,5⟩,
 ⟨9250084424553804604,72,5⟩,⟨9250062940875493590,70,5⟩,⟨9250055787717018564,70,5⟩,
 ⟨9250034352395955135,70,5⟩,⟨9250027215328861180,70,5⟩,⟨9250005828199060586,70,5⟩,
 ⟨9249998707168147294,70,5⟩,⟨9249977368064390536,70,5⟩,⟨9249970263014712008,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1656_checked : checkRawRecords 1656 lowRows1656 = true := by decide +kernel

private def lowRows1680 : List RawLow := [
 ⟨9249948971772541406,70,5⟩,⟨9249941882649404782,70,5⟩,⟨9249920639105119564,70,5⟩,
 ⟨9249913565854083554,70,5⟩,⟨9249892369844735490,70,5⟩,⟨9249885312411608924,72,5⟩,
 ⟨9249864163774997976,70,5⟩,⟨9249857122105838366,70,5⟩,⟨9249836020680508372,70,5⟩,
 ⟨9249828994721620472,70,5⟩,⟨9249807940346854874,70,5⟩,⟨9249800930044789258,70,5⟩,
 ⟨9249779922560606834,70,5⟩,⟨9249772927862158488,72,5⟩,⟨9249751967109309138,70,5⟩,
 ⟨9249744987961516052,72,5⟩,⟨9249724073781476598,70,5⟩,⟨9249717110131618374,70,5⟩,
 ⟨9249696242366588392,70,5⟩,⟨9249689294162184860,70,5⟩,⟨9249668472655082548,70,5⟩,
 ⟨9249661539843892388,70,5⟩,⟨9249640764438350452,72,5⟩,⟨9249633846968369840,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1680_checked : checkRawRecords 1680 lowRows1680 = true := by decide +kernel

private def lowRows1704 : List RawLow := [
 ⟨9249613117508731416,70,5⟩,⟨9249606215328192651,70,5⟩,⟨9249585531659507248,72,5⟩,
 ⟨9249578644716877424,70,5⟩,⟨9249558006684896907,70,5⟩,⟨9249551134928876562,70,5⟩,
 ⟨9249530542380051144,70,5⟩,⟨9249523685759572940,72,5⟩,⟨9249503138541047223,70,5⟩,
 ⟨9249496297005274624,72,5⟩,⟨9249475794964883646,70,5⟩,⟨9249468968463209610,70,5⟩,
 ⟨9249448511449474934,70,5⟩,⟨9249441699931520611,70,5⟩,⟨9249421287793646440,70,5⟩,
 ⟨9249414491209259878,70,5⟩,⟨9249394123797129184,70,5⟩,⟨9249387342096384050,70,5⟩,
 ⟨9249367019260554742,70,5⟩,⟨9249360252393749044,70,5⟩,⟨9249339973985450160,70,5⟩,
 ⟨9249333221903104984,70,5⟩,⟨9249312987774232900,70,5⟩,⟨9249306250427091150,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1704_checked : checkRawRecords 1704 lowRows1704 = true := by decide +kernel

private def lowRows1728 : List RawLow := [
 ⟨9249286060430205828,72,5⟩,⟨9249279337769230983,70,5⟩,⟨9249259191757552232,72,5⟩,
 ⟨9249252483733927096,70,5⟩,⟨9249232381561330871,70,5⟩,⟨9249225688126456350,70,5⟩,
 ⟨9249205629647471060,70,5⟩,⟨9249198950752964936,70,5⟩,⟨9249178935822767792,70,5⟩,
 ⟨9249172271420463506,70,5⟩,⟨9249152299894876888,70,5⟩,⟨9249145649936822335,70,5⟩,
 ⟨9249125721672310182,70,5⟩,⟨9249119086110766508,72,5⟩,⟨9249099200964430732,70,5⟩,
 ⟨9249092579751871152,70,5⟩,⟨9249072737581448076,72,5⟩,⟨9249066130670556682,70,5⟩,
 ⟨9249046331334413511,70,5⟩,⟨9249039738678084100,70,5⟩,⟨9249019982035215398,70,5⟩,
 ⟨9249013403586550307,70,5⟩,⟨9248993689496574516,70,5⟩,⟨9248987125208883462,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1728_checked : checkRawRecords 1728 lowRows1728 = true := by decide +kernel

private def lowRows1752 : List RawLow := [
 ⟨9248967453532039430,70,5⟩,⟨9248960903358838358,70,5⟩,⟨9248941273955981900,72,5⟩,
 ⟨9248934737850991838,70,5⟩,⟨9248915150583592318,70,5⟩,⟨9248908628500738240,70,5⟩,
 ⟨9248889083230875167,70,5⟩,⟨9248882575124284872,70,5⟩,⟨9248863071714644530,70,5⟩,
 ⟨9248856577538647512,70,5⟩,⟨9248837115852519608,72,5⟩,⟨9248830635561645947,70,5⟩,
 ⟨9248811215462920284,70,5⟩,⟨9248804749011899536,70,5⟩,⟨9248785370365062700,70,5⟩,
 ⟨9248778917708822804,70,5⟩,⟨9248759580378954880,70,5⟩,⟨9248753141472621062,70,5⟩,
 ⟨9248733845325392372,72,5⟩,⟨9248727420124286063,70,5⟩,⟨9248708165025953926,70,5⟩,
 ⟨9248701753485591682,70,5⟩,⟨9248682539302997184,70,5⟩,⟨9248676141379089618,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1752_checked : checkRawRecords 1752 lowRows1752 = true := by decide +kernel

private def lowRows1776 : List RawLow := [
 ⟨9248656967979654424,70,5⟩,⟨9248650583628105144,70,5⟩,⟨9248631450879828310,70,5⟩,
 ⟨9248625080056732862,70,5⟩,⟨9248605987828187684,70,5⟩,⟨9248599630489832500,72,5⟩,
 ⟨9248580578650163374,70,5⟩,⟨9248574234753024738,70,5⟩,⟨9248555223171944043,70,5⟩,
 ⟨9248548892672687044,70,5⟩,⟨9248529921220472052,70,5⟩,⟨9248523604075949564,70,5⟩,
 ⟨9248504672623439358,70,5⟩,⟨9248498368790691018,70,5⟩,⟨9248479477209283439,70,5⟩,
 ⟨9248473186645534628,72,5⟩,⟨9248454334807183242,70,5⟩,⟨9248448057469844080,70,5⟩,
 ⟨9248429245247055159,70,5⟩,⟨9248422981093719500,70,5⟩,⟨9248404208359549030,70,5⟩,
 ⟨9248397957347993470,70,5⟩,⟨9248379223976044172,70,5⟩,⟨9248372986064227056,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1776_checked : checkRawRecords 1776 lowRows1776 = true := by decide +kernel

private def lowRows1800 : List RawLow := [
 ⟨9248354291928645431,70,5⟩,⟨9248348067074705878,70,5⟩,⟨9248329412050179268,70,5⟩,
 ⟨9248323200212436184,70,5⟩,⟨9248304584174189855,70,5⟩,⟨9248298385311140976,70,5⟩,
 ⟨9248279808134935216,70,5⟩,⟨9248273622205256135,70,5⟩,⟨9248255083767383378,70,5⟩,
 ⟨9248248910729926590,70,5⟩,⟨9248230410907208550,70,5⟩,⟨9248224250721002504,70,5⟩,
 ⟨9248205789390787332,70,5⟩,⟨9248199642015035484,72,5⟩,⟨9248181219055194944,72,5⟩,
 ⟨9248175084449274820,70,5⟩,⟨9248156699738201483,70,5⟩,⟨9248150577861663744,70,5⟩,
 ⟨9248132231278268194,70,5⟩,⟨9248126122090835711,70,5⟩,⟨9248107813514543784,70,5⟩,
 ⟨9248101716976110715,70,5⟩,⟨9248083446286860735,70,5⟩,⟨9248077362357491616,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1800_checked : checkRawRecords 1800 lowRows1800 = true := by decide +kernel

private def lowRows1824 : List RawLow := [
 ⟨9248059129435731668,70,5⟩,⟨9248053058075660498,70,5⟩,⟨9248034862802345707,70,5⟩,
 ⟨9248028803971975048,70,5⟩,⟨9248010646228564876,72,5⟩,⟨9248004599888464958,70,5⟩,
 ⟨9247986479556920528,70,5⟩,⟨9247980445667828350,70,5⟩,⟨9247962362630609776,70,5⟩,
 ⟨9247956341153428228,70,5⟩,⟨9247938295293491962,70,5⟩,⟨9247932286189288942,70,5⟩,
 ⟨9247914277390085152,70,5⟩,⟨9247908280620092692,70,5⟩,⟨9247890308765562638,70,5⟩,
 ⟨9247884324291176034,70,5⟩,⟨9247866389265749476,70,5⟩,⟨9247860417048526424,70,5⟩,
 ⟨9247842518737119036,70,5⟩,⟨9247836558738778778,70,5⟩,⟨9247818697026789586,70,5⟩,
 ⟨9247812749209212052,70,5⟩,⟨9247794923982520882,70,5⟩,⟨9247788988307745848,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1824_checked : checkRawRecords 1824 lowRows1824 = true := by decide +kernel

private def lowRows1848 : List RawLow := [
 ⟨9247771199452710792,70,5⟩,⟨9247765275882937039,70,5⟩,⟨9247747523286391940,72,5⟩,
 ⟨9247741611783976412,70,5⟩,⟨9247723895333228370,70,5⟩,⟨9247717995860685346,70,5⟩,
 ⟨9247700315443512218,70,5⟩,⟨9247694427963512486,70,5⟩,⟨9247676783468160430,70,5⟩,
 ⟨9247670907943530470,70,5⟩,⟨9247653299258711483,70,5⟩,⟨9247647435652432646,70,5⟩,
 ⟨9247629862667322131,70,5⟩,⟨9247624010942529832,70,5⟩,⟨9247606473546764170,70,5⟩,
 ⟨9247600633666747082,70,5⟩,⟨9247583131750421231,70,5⟩,⟨9247577303678620484,70,5⟩,
 ⟨9247559837132285580,70,5⟩,⟨9247554020832293968,70,5⟩,⟨9247536589546954948,72,5⟩,
 ⟨9247530784982516142,70,5⟩,⟨9247513388849629386,70,5⟩,⟨9247507595984637136,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1848_checked : checkRawRecords 1848 lowRows1848 = true := by decide +kernel

private def lowRows1872 : List RawLow := [
 ⟨9247490234896108114,70,5⟩,⟨9247484453694605488,70,5⟩,⟨9247467127542786430,70,5⟩,
 ⟨9247461357968965022,70,5⟩,⟨9247444066646652598,70,5⟩,⟨9247438308664851764,72,5⟩,
 ⟨9247421052065284782,70,5⟩,⟨9247415305639990879,70,5⟩,⟨9247398083656847990,70,5⟩,
 ⟨9247392348752693606,70,5⟩,⟨9247375161280091036,70,5⟩,⟨9247369437861854242,70,5⟩,
 ⟨9247352284794343522,70,5⟩,⟨9247346572826947114,70,5⟩,⟨9247329454059512844,70,5⟩,
 ⟨9247323753508023600,70,5⟩,⟨9247306668936081204,70,5⟩,⟨9247300979765709144,70,5⟩,
 ⟨9247283929285102656,72,5⟩,⟨9247278251461200298,70,5⟩,⟨9247261234968200160,70,5⟩,
 ⟨9247255568456261792,70,5⟩,⟨9247238585847562655,70,5⟩,⟨9247232930613223604,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1872_checked : checkRawRecords 1872 lowRows1872 = true := by decide +kernel

private def lowRows1896 : List RawLow := [
 ⟨9247215981785942154,70,5⟩,⟨9247210337794978067,70,5⟩,⟨9247193422646650856,72,5⟩,
 ⟨9247187789864976975,70,5⟩,⟨9247170908293558276,72,5⟩,⟨9247165286687228724,70,5⟩,
 ⟨9247148438591088387,70,5⟩,⟨9247142828126295456,72,5⟩,⟨9247126013404216784,72,5⟩,
 ⟨9247120414047290240,70,5⟩,⟨9247103632598467876,72,5⟩,⟨9247098044315874240,70,5⟩,
 ⟨9247081296039912074,70,5⟩,⟨9247075718798253934,70,5⟩,⟨9247059003595163008,70,5⟩,
 ⟨9247053437361178328,70,5⟩,⟨9247036755131374766,70,5⟩,⟨9247031199871936191,70,5⟩,
 ⟨9247014550516239142,70,5⟩,⟨9247009006198353316,70,5⟩,⟨9246992389617982902,70,5⟩,
 ⟨9246986856208789786,70,5⟩,⟨9246970272305365064,70,5⟩,⟨9246964749772137264,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1896_checked : checkRawRecords 1896 lowRows1896 = true := by decide +kernel

private def lowRows1920 : List RawLow := [
 ⟨9246948198447674211,70,5⟩,⟨9246942686757816298,70,5⟩,⟨9246926167914725792,70,5⟩,
 ⟨9246920667035773642,70,5⟩,⟨9246904180576859466,70,5⟩,⟨9246898690476479588,70,5⟩,
 ⟨9246882236304936448,70,5⟩,⟨9246876756950925330,70,5⟩,⟨9246860334970336872,72,5⟩,
 ⟨9246854866330620324,70,5⟩,⟨9246838476444957182,70,5⟩,⟨9246833018487589680,70,5⟩,
 ⟨9246816660601207515,70,5⟩,⟨9246811213294371556,70,5⟩,⟨9246794887312009128,70,5⟩,
 ⟨9246789450624014584,72,5⟩,⟨9246773156450791816,72,5⟩,⟨9246767730350075300,72,5⟩,
 ⟨9246751467891491368,72,5⟩,⟨9246746052346615588,72,5⟩,⟨9246729821508547016,72,5⟩,
 ⟨9246724416488200148,70,5⟩,⟨9246708217176898916,72,5⟩,⟨9246702822649893972,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1920_checked : checkRawRecords 1920 lowRows1920 = true := by decide +kernel

private def lowRows1944 : List RawLow := [
 ⟨9246686654771985638,70,5⟩,⟨9246681270707259846,70,5⟩,⟨9246665134169741672,70,5⟩,
 ⟨9246659760536355850,70,5⟩,⟨9246643655246594944,70,5⟩,⟨9246638292013732886,70,5⟩,
 ⟨9246622217879464360,70,5⟩,⟨9246616865016432220,70,5⟩,⟨9246600821945757350,70,5⟩,
 ⟨9246595479421983034,70,5⟩,⟨9246579467323367438,70,5⟩,⟨9246574135108399990,70,5⟩,
 ⟨9246558153890671814,70,5⟩,⟨9246552831954180824,72,5⟩,⟨9246536881526528936,70,5⟩,
 ⟨9246531569838303938,70,5⟩,⟨9246515650110276134,70,5⟩,⟨9246510348640226006,70,5⟩,
 ⟨9246494459521727239,70,5⟩,⟨9246489168239879612,70,5⟩,⟨9246473309641170210,70,5⟩,
 ⟨9246468028517670883,70,5⟩,⟨9246452200349364796,70,5⟩,⟨9246446929354477148,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1944_checked : checkRawRecords 1944 lowRows1944 = true := by decide +kernel

private def lowRows1968 : List RawLow := [
 ⟨9246431131527540194,70,5⟩,⟨9246425870631644602,70,5⟩,⟨9246410103057392728,70,5⟩,
 ⟨9246404852230985994,70,5⟩,⟨9246389114821083551,70,5⟩,⟨9246383874034778320,70,5⟩,
 ⟨9246368166701236338,70,5⟩,⟨9246362935925760534,70,5⟩,⟨9246347258580935018,70,5⟩,
 ⟨9246342037787131270,70,5⟩,⟨9246326390343721502,70,5⟩,⟨9246321179502546584,70,5⟩,
 ⟨9246305561873593430,70,5⟩,⟨9246300360956117698,70,5⟩,⟨9246284773055001936,70,5⟩,
 ⟨9246279582032408768,70,5⟩,⟨9246264023772849414,70,5⟩,⟨9246258842616434660,72,5⟩,
 ⟨9246243313912487314,70,5⟩,⟨9246238142593658744,70,5⟩,⟨9246222643359713938,70,5⟩,
 ⟨9246217481849990688,72,5⟩,⟨9246202012000772248,70,5⟩,⟨9246196860271784286,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1968_checked : checkRawRecords 1968 lowRows1968 = true := by decide +kernel

private def lowRows1992 : List RawLow := [
 ⟨9246181419722347700,70,5⟩,⟨9246176277745835276,70,5⟩,⟨9246160866411566080,70,5⟩,
 ⟨9246155734159379188,70,5⟩,⟨9246140351955991354,70,5⟩,⟨9246135229400089200,70,5⟩,
 ⟨9246119876243623530,70,5⟩,⟨9246114763356074000,70,5⟩,⟨9246099439162896540,70,5⟩,
 ⟨9246094335915875668,70,5⟩,⟨9246079040602676124,72,5⟩,⟨9246073946968467572,70,5⟩,
 ⟨9246058680452257738,70,5⟩,⟨9246053596403252264,70,5⟩,⟨9246038358601364456,70,5⟩,
 ⟨9246033284110059403,70,5⟩,⟨9246018074940144904,72,5⟩,⟨9246013009979143682,70,5⟩,
 ⟨9245997829359171204,72,5⟩,⟨9245992773901182770,70,5⟩,⟨9245977621749436910,70,5⟩,
 ⟨9245972575767275262,70,5⟩,⟨9245957452002354976,70,5⟩,⟨9245952415468938648,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows1992_checked : checkRawRecords 1992 lowRows1992 = true := by decide +kernel

private def lowRows2016 : List RawLow := [
 ⟨9245937320009755730,70,5⟩,⟨9245932292898107284,70,5⟩,⟨9245917225663884866,70,5⟩,
 ⟨9245912207947130386,70,5⟩,⟨9245897168857401424,72,5⟩,⟨9245892160508770028,70,5⟩,
 ⟨9245877149483375822,70,5⟩,⟨9245872150476199154,70,5⟩,⟨9245857167435287852,70,5⟩,
 ⟨9245852177742999599,70,5⟩,⟨9245837222607024732,70,5⟩,⟨9245832242203160126,70,5⟩,
 ⟨9245817314892879138,70,5⟩,⟨9245812343751074474,70,5⟩,⟨9245797444187547260,72,5⟩,
 ⟨9245792482281539408,72,5⟩,⟨9245777610386126874,70,5⟩,⟨9245772657689752798,70,5⟩,
 ⟨9245757813384115408,70,5⟩,⟨9245752869871311690,70,5⟩,⟨9245738053077408040,72,5⟩,
 ⟨9245733118722210398,70,5⟩,⟨9245718329362295794,70,5⟩,⟨9245713404138838612,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows2016_checked : checkRawRecords 2016 lowRows2016 = true := by decide +kernel

private def lowRows2040 : List RawLow := [
 ⟨9245698642135463646,70,5⟩,⟨9245693726017979503,70,5⟩,⟨9245678991293988648,70,5⟩,
 ⟨9245674084256807850,70,5⟩,⟨9245659376735338062,70,5⟩,⟨9245654478752888178,70,5⟩]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem lowRows2040_checked : checkRawRecords 2040 lowRows2040 = true := by decide +kernel

end OMA.A115257Cubic

/- Verified coverage of the checked low-degree records. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma eleven_le_degree (i : ℕ) : 11 ≤ lowDegree i := by
  unfold lowDegree; split_ifs <;> omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem indexed_block (k : Fin 86) (j : ℕ)
    (hij : k.val*24+j < 2046) (hj : j < 24)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) :
    ¬ g ∣ polyQ (lowDegree (k.val*24+j)) := by
  fin_cases k
  · change ¬g ∣ polyQ (lowDegree (0+j))
    have hj' : j < lowRows0.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows0_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (24+j))
    have hj' : j < lowRows24.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows24_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (48+j))
    have hj' : j < lowRows48.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows48_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (72+j))
    have hj' : j < lowRows72.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows72_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (96+j))
    have hj' : j < lowRows96.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows96_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (120+j))
    have hj' : j < lowRows120.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows120_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (144+j))
    have hj' : j < lowRows144.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows144_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (168+j))
    have hj' : j < lowRows168.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows168_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (192+j))
    have hj' : j < lowRows192.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows192_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (216+j))
    have hj' : j < lowRows216.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows216_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (240+j))
    have hj' : j < lowRows240.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows240_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (264+j))
    have hj' : j < lowRows264.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows264_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (288+j))
    have hj' : j < lowRows288.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows288_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (312+j))
    have hj' : j < lowRows312.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows312_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (336+j))
    have hj' : j < lowRows336.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows336_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (360+j))
    have hj' : j < lowRows360.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows360_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (384+j))
    have hj' : j < lowRows384.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows384_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (408+j))
    have hj' : j < lowRows408.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows408_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (432+j))
    have hj' : j < lowRows432.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows432_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (456+j))
    have hj' : j < lowRows456.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows456_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (480+j))
    have hj' : j < lowRows480.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows480_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (504+j))
    have hj' : j < lowRows504.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows504_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (528+j))
    have hj' : j < lowRows528.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows528_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (552+j))
    have hj' : j < lowRows552.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows552_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (576+j))
    have hj' : j < lowRows576.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows576_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (600+j))
    have hj' : j < lowRows600.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows600_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (624+j))
    have hj' : j < lowRows624.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows624_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (648+j))
    have hj' : j < lowRows648.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows648_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (672+j))
    have hj' : j < lowRows672.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows672_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (696+j))
    have hj' : j < lowRows696.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows696_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (720+j))
    have hj' : j < lowRows720.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows720_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (744+j))
    have hj' : j < lowRows744.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows744_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (768+j))
    have hj' : j < lowRows768.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows768_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (792+j))
    have hj' : j < lowRows792.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows792_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (816+j))
    have hj' : j < lowRows816.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows816_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (840+j))
    have hj' : j < lowRows840.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows840_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (864+j))
    have hj' : j < lowRows864.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows864_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (888+j))
    have hj' : j < lowRows888.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows888_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (912+j))
    have hj' : j < lowRows912.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows912_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (936+j))
    have hj' : j < lowRows936.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows936_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (960+j))
    have hj' : j < lowRows960.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows960_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (984+j))
    have hj' : j < lowRows984.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows984_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1008+j))
    have hj' : j < lowRows1008.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1008_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1032+j))
    have hj' : j < lowRows1032.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1032_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1056+j))
    have hj' : j < lowRows1056.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1056_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1080+j))
    have hj' : j < lowRows1080.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1080_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1104+j))
    have hj' : j < lowRows1104.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1104_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1128+j))
    have hj' : j < lowRows1128.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1128_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1152+j))
    have hj' : j < lowRows1152.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1152_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1176+j))
    have hj' : j < lowRows1176.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1176_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1200+j))
    have hj' : j < lowRows1200.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1200_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1224+j))
    have hj' : j < lowRows1224.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1224_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1248+j))
    have hj' : j < lowRows1248.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1248_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1272+j))
    have hj' : j < lowRows1272.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1272_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1296+j))
    have hj' : j < lowRows1296.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1296_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1320+j))
    have hj' : j < lowRows1320.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1320_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1344+j))
    have hj' : j < lowRows1344.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1344_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1368+j))
    have hj' : j < lowRows1368.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1368_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1392+j))
    have hj' : j < lowRows1392.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1392_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1416+j))
    have hj' : j < lowRows1416.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1416_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1440+j))
    have hj' : j < lowRows1440.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1440_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1464+j))
    have hj' : j < lowRows1464.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1464_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1488+j))
    have hj' : j < lowRows1488.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1488_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1512+j))
    have hj' : j < lowRows1512.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1512_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1536+j))
    have hj' : j < lowRows1536.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1536_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1560+j))
    have hj' : j < lowRows1560.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1560_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1584+j))
    have hj' : j < lowRows1584.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1584_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1608+j))
    have hj' : j < lowRows1608.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1608_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1632+j))
    have hj' : j < lowRows1632.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1632_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1656+j))
    have hj' : j < lowRows1656.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1656_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1680+j))
    have hj' : j < lowRows1680.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1680_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1704+j))
    have hj' : j < lowRows1704.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1704_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1728+j))
    have hj' : j < lowRows1728.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1728_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1752+j))
    have hj' : j < lowRows1752.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1752_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1776+j))
    have hj' : j < lowRows1776.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1776_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1800+j))
    have hj' : j < lowRows1800.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1800_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1824+j))
    have hj' : j < lowRows1824.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1824_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1848+j))
    have hj' : j < lowRows1848.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1848_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1872+j))
    have hj' : j < lowRows1872.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1872_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1896+j))
    have hj' : j < lowRows1896.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1896_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1920+j))
    have hj' : j < lowRows1920.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1920_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1944+j))
    have hj' : j < lowRows1944.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1944_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1968+j))
    have hj' : j < lowRows1968.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1968_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (1992+j))
    have hj' : j < lowRows1992.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows1992_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (2016+j))
    have hj' : j < lowRows2016.length := by
      change j < 24
      exact hj
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows2016_checked j hj') hg hd
  · change ¬g ∣ polyQ (lowDegree (2040+j))
    have hj' : j < lowRows2040.length := by
      change j < 6
      change 2040+j < 2046 at hij
      omega
    exact no_cubic_of_low_record (eleven_le_degree _) (lowDegree_odd _) _
      (get_checked_raw_record lowRows2040_checked j hj') hg hd

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem no_cubic_at_low_index {i : ℕ} (hi : i < 2046)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ (lowDegree i) := by
  have hki : i/24 < 86 := by omega
  let k : Fin 86 := ⟨i/24,hki⟩
  have he : k.val*24+i%24 = i := by dsimp [k]; omega
  rw [← he]
  exact indexed_block k (i%24) (by omega) (by omega) hg hd


end OMA.A115257Cubic

/- Complete exclusion of cubic factors in all eligible odd degrees. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257

theorem no_cubic_any_odd_degree {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  have ⟨_,he⟩ := bounded_cubic_cases hn ho hg hd hdiv
  by_cases hhigh : 26112 ≤ n
  · exact no_cubic_above_26112 hhigh ho hg hd hdiv
  by_cases hmid : 12291 ≤ n
  · rcases he with h3 | h5
    · exact packed_no_cubic_between_12291_26107 hmid (by omega) h3 hg hd hdiv
    · exact packed_no_cubic_between_12293_26109 (by omega) (by omega) h5 hg hd hdiv
  by_cases hmid' : 8195 ≤ n
  · rcases he with h3 | h5
    · exact packed_no_cubic_between_8195_12283 hmid' (by omega) h3 hg hd hdiv
    · exact packed_no_cubic_between_8197_12285 (by omega) (by omega) h5 hg hd hdiv
  have hindex : ∃ i < 2046, lowDegree i = n := by
    rcases he with h3 | h5
    · exact ⟨2*(n/8-1),by omega,by simp [lowDegree]; omega⟩
    · exact ⟨2*(n/8-1)+1,by omega,by simp [lowDegree]; omega⟩
  obtain ⟨i,hi,rfl⟩ := hindex
  exact no_cubic_at_low_index hi hg hd hdiv

end OMA.A115257Cubic

open Polynomial OeisA115257 OMA.A115257Cubic

theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro r m hr ho hm _ _ _ g hg hd
  have hpow : 8 ≤ 2^r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hn : 11 ≤ 2^r+m := by omega
  have hOdd : Odd (2^r+m) := by
    obtain ⟨w, hw⟩ := (dvd_pow_self 2 (show r ≠ 0 by omega) : 2 ∣ 2^r)
    obtain ⟨v,hv⟩ := ho
    exact ⟨w+v,by omega⟩
  exact no_cubic_any_odd_degree hn hOdd hg hd

