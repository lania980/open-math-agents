import OMAReductions.R_DirichletCharacter_simple_prop_lt_R1_H1_R1
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
An off-critical zero has a reflected companion at the same height. The conjugation
lemmas for a nonprincipal character are adapted from the merged proof of
`DirichletCharacter.simple_prop_lt.R1.H2` credited to @carterleffen. That source
includes work from Zeta23, copyright 2026 Anthropic, PBC, licensed under Apache 2.0.
-/

open Complex Set Filter Topology ZetaZeros
open scoped ComplexConjugate

private lemma ne_one_of_char_ne_one {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ1 : χ ≠ 1) :
    M ≠ 1 := by
  intro hM
  subst hM
  exact hχ1 (Subsingleton.elim _ _)

private lemma chi_inv_apply_eq_conj {M : ℕ} (χ : DirichletCharacter ℂ M) (a : ZMod M) :
    χ⁻¹ a = conj (χ a) := by
  by_cases ha : IsUnit a
  · rw [MulChar.inv_apply_eq_inv', Complex.inv_def]
    have hn : Complex.normSq (χ a) = 1 := by
      rw [Complex.normSq_eq_norm_sq, ← ha.unit_spec, χ.unit_norm_eq_one, one_pow]
    rw [hn]; simp
  · rw [χ⁻¹.map_nonunit ha, χ.map_nonunit ha, map_zero]

private lemma gammaFactor_ne_zero_of_re_pos {M : ℕ} (χ : DirichletCharacter ℂ M) {s : ℂ}
    (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Gammaℝ_ne_zero_of_re_pos hs
  · exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma LFunction_inv_conj_of_one_lt_re {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (hχ1 : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    conj (DirichletCharacter.LFunction χ⁻¹ (conj s)) = DirichletCharacter.LFunction χ s := by
  have hM1 : M ≠ 1 := ne_one_of_char_ne_one hχ1
  have hs' : 1 < (conj s).re := by rwa [Complex.conj_re]
  rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hs',
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h0inv : (fun n : ℕ => χ⁻¹ n) 0 = 0 := by simpa using χ⁻¹.map_zero' hM1
  have h0 : (fun n : ℕ => χ n) 0 = 0 := by simpa using χ.map_zero' hM1
  rw [LSeries_def₀ h0inv, LSeries_def₀ h0]
  have hstar : star (∑' (n : ℕ), χ⁻¹ n / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star (χ⁻¹ n / (n : ℂ) ^ (conj s)) := tsum_star
  calc conj (∑' (n : ℕ), χ⁻¹ n / (n : ℂ) ^ (conj s))
      = ∑' (n : ℕ), star (χ⁻¹ n / (n : ℂ) ^ (conj s)) := hstar
    _ = ∑' (n : ℕ), χ n / (n : ℂ) ^ s := by
        congr 1
        funext n
        have harg : ((n : ℂ)).arg ≠ Real.pi := by
          rw [Complex.natCast_arg]
          exact Ne.symm Real.pi_ne_zero
        have hpow : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
          have h := Complex.cpow_conj (n : ℂ) s harg
          rwa [Complex.conj_natCast] at h
        show star (χ⁻¹ n / (n : ℂ) ^ (conj s)) = χ n / (n : ℂ) ^ s
        rw [star_div₀, chi_inv_apply_eq_conj, hpow]
        simp

private lemma LFunction_inv_conj {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (hχ1 : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ⁻¹ (conj s) = conj (DirichletCharacter.LFunction χ s) := by
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) univ :=
    (DirichletCharacter.differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ
  have hLt : AnalyticOnNhd ℂ
      (fun z => conj (DirichletCharacter.LFunction χ⁻¹ (conj z))) univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    have hd := (DirichletCharacter.differentiable_LFunction (inv_ne_one.mpr hχ1) (conj z)).conj_conj
    rw [Complex.conj_conj] at hd
    exact hd.differentiableWithinAt
  have hagree : (fun z => conj (DirichletCharacter.LFunction χ⁻¹ (conj z)))
      =ᶠ[nhds (2 : ℂ)] DirichletCharacter.LFunction χ := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact LFunction_inv_conj_of_one_lt_re χ hχ1 hz
  have heq := hLt.eqOn_of_preconnected_of_eventuallyEq hL isPreconnected_univ (mem_univ 2) hagree
  have h3 : conj (DirichletCharacter.LFunction χ⁻¹ (conj s)) = DirichletCharacter.LFunction χ s :=
    heq (mem_univ s)
  calc DirichletCharacter.LFunction χ⁻¹ (conj s)
      = conj (conj (DirichletCharacter.LFunction χ⁻¹ (conj s))) := (Complex.conj_conj _).symm
    _ = conj (DirichletCharacter.LFunction χ s) := by rw [h3]

private theorem reflect_vanish {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (hp : χ.IsPrimitive)
    {z : ℂ} (lo : 0 < z.re) (hi : z.re < 1) (zero : χ.LFunction z = 0) :
    χ.LFunction (1 - conj z) = 0 := by
  have invzero : χ⁻¹.LFunction (conj z) = 0 := by
    by_cases principal : χ = 1
    · have hm : M = 1 := by
        have h := hp
        rw [DirichletCharacter.IsPrimitive,principal,DirichletCharacter.conductor_one] at h
        exact h.symm
      subst M
      rw [DirichletCharacter.LFunction_modOne_eq] at zero ⊢
      rw [riemannZeta_conj,zero,map_zero]
    · rw [LFunction_inv_conj χ principal,zero,map_zero]
  have lc : 0 < (conj z).re := by simpa using lo
  have left : 0 < (1 - conj z).re := by simp; linarith
  have nz {s : ℂ} (h : 0 < s.re) : s ≠ 0 := by rintro rfl; simp at h
  have e := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (conj z) (Or.inl (nz lc))
  rw [invzero] at e
  have comp := (div_eq_zero_iff.mp e.symm).resolve_right (gammaFactor_ne_zero_of_re_pos χ⁻¹ lc)
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (1-conj z) (Or.inl (nz left)),
    hp.completedLFunction_one_sub (conj z),comp,mul_zero,zero_div]

private theorem positive_order {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {z : ℂ}
    (hz : z ≠ 1) (vanish : χ.LFunction z = 0) : 0 < analyticOrderNatAt χ.LFunction z := by
  have ana : AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro s hs
    exact (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
  have wh : z ∈ ({1}ᶜ : Set ℂ) := hz
  have two : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have connected : IsConnected ({1}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1
  have finite : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    apply ana.analyticOrderAt_ne_top_of_isPreconnected connected.isPreconnected two wh
    rw [(ana 2 two).analyticOrderAt_eq_zero.mpr (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num)) (by norm_num))]
    exact ENat.zero_ne_top
  have nonzero := (ana z wh).analyticOrderAt_ne_zero.mpr vanish
  unfold analyticOrderNatAt
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp finite
  rw [← hn] at nonzero ⊢
  simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at nonzero ⊢
  omega

-- Credit: @csjune
theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_lt_R1_H1_R1.H1 := by
  intro M _ χ hp T _ Z hZ
  dsimp only
  intro z hz off _
  have zh : z ∈ nontrivialZeros χ.LFunction T (2*T) := hZ ▸ (show z ∈ (Z : Set ℂ) from hz)
  obtain ⟨z0,lo,hi,bot,top⟩ := zh
  let w := 1 - conj z
  have re : w.re = 1-z.re := by simp [w]
  have im : w.im = z.im := by simp [w]
  have zw : χ.LFunction w = 0 := reflect_vanish χ hp lo hi z0
  have neq : w ≠ z := by
    intro same
    have he := congrArg Complex.re same
    exact off (by linarith)
  have w1 : w ≠ 1 := by
    intro eq
    have he : w.re = 1 := by rw [eq]; rfl
    linarith
  refine ⟨w, ?_, neq, im, positive_order χ w1 zw⟩
  change w ∈ (Z : Set ℂ)
  rw [hZ]
  exact ⟨zw,by linarith,by linarith,im ▸ bot,im ▸ top⟩
