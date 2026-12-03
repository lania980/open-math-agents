import OMAStatements.S_mo_277609
import Mathlib

open OMA.S_mo_277609 Polynomial Matrix

private noncomputable def basisM : Mat P := !![X, 0; 0, 1]
private theorem actionM (v : Fin 2 → P) : basisM.mulVec v = ![X * v 0, v 1] := by
  ext i
  fin_cases i <;> simp [basisM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem detChart (z : K) (A : Mat P) :
    (chart z A).det = Polynomial.aeval z A.det := by
  simp [chart, Matrix.det_fin_two]

private theorem degChart (z : K) (A : Mat P) (h : IsUnit A.det) :
    (chart z A).det ≠ 0 ∧ (chart z A).det.intDegree = 0 := by
  obtain ⟨r, hr, he⟩ := Polynomial.isUnit_iff.mp h
  rw [detChart, ← he, Polynomial.aeval_C]
  change RatFunc.C r ≠ 0 ∧ _
  constructor
  · simpa using hr.ne_zero
  · exact RatFunc.intDegree_C r

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277609.main) := by
  intro H
  have hi : Function.Injective basisM.mulVec := by
    intro v w h
    rw [actionM, actionM] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    funext i
    fin_cases i
    · exact mul_left_cancel₀ Polynomial.X_ne_zero h0
    · exact h1
  have hk : Set.range basisM.mulVec = kerSections := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      change ((basisM.mulVec w) 0).eval 0 = 0
      rw [actionM]
      simp
    · intro hv
      change (v 0).eval 0 = 0 at hv
      have hv' : (v 0).coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        exact hv
      have hd : X ∣ v 0 := Polynomial.X_dvd_iff.mpr hv'
      obtain ⟨p, hp⟩ := hd
      refine ⟨![p, v 1], ?_⟩
      rw [actionM]
      ext i
      fin_cases i <;> simp [hp]
  obtain ⟨A, B, ha, hb, c, hc, eqn⟩ := H basisM hi hk
  have eqd := congrArg Matrix.det eqn
  rw [Matrix.det_mul, Matrix.det_smul] at eqd
  have hm : (chart RatFunc.X basisM).det = RatFunc.X := by
    rw [detChart]
    simp [basisM, Matrix.det_fin_two]
  rw [hm] at eqd
  simp only [Fintype.card_fin, pow_two] at eqd
  obtain ⟨hA, dA⟩ := degChart RatFunc.X A ha
  obtain ⟨hB, dB⟩ := degChart RatFunc.X⁻¹ B hb
  have e := congrArg RatFunc.intDegree eqd
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero hA, RatFunc.intDegree_X, dA,
    RatFunc.intDegree_mul (mul_ne_zero hc hc) hB, RatFunc.intDegree_mul hc hc, dB] at e
  omega
