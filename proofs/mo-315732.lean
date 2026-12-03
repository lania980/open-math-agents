import OMAStatements.S_mo_315732
import Mathlib

namespace OMA.P_mo_315732
open OMA.S_mo_315732 Filter

/-- Linear lower bound of the error function on the unit interval. -/
lemma erf_lb (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 3 ≤ erf x := by
  unfold erf
  have hint : ∫ u in (0 : ℝ)..x, Real.exp (-1) ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := by
    apply intervalIntegral.integral_mono_on h0
    · exact continuous_const.intervalIntegrable _ _
    · exact (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).intervalIntegrable _ _
    · intro u hu
      apply Real.exp_le_exp.2
      have : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      linarith
  have hc : ∫ u in (0 : ℝ)..x, Real.exp (-1) = x * Real.exp (-1) := by
    rw [intervalIntegral.integral_const]
    simp
  rw [hc] at hint
  have he : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hp : 0 < Real.exp 1 := Real.exp_pos 1
    rw [one_div]
    exact inv_anti₀ hp h3
  have hsq : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith [Real.pi_le_four]
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2 : (1 : ℝ) ≤ 2 / Real.sqrt Real.pi := by
    rw [le_div_iff₀ hsp]
    linarith
  have hI : x / 3 ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := by
    have : x * (1 / 3) ≤ x * Real.exp (-1) := mul_le_mul_of_nonneg_left he h0
    linarith
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := by
    have : 0 ≤ x / 3 := by positivity
    linarith
  calc x / 3 ≤ ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := hI
    _ = 1 * ∫ u in (0 : ℝ)..x, Real.exp (-(u ^ 2)) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hI0

lemma real_core (D s e : ℝ) (hs : 1 ≤ s) (hD : s * s = D) (he : 1 / s / 3 ≤ e) :
    D / 18 ≤ Real.exp (D * e) - 1 := by
  have hs0 : 0 < s := by linarith
  have hD0 : 0 ≤ D := by rw [← hD]; positivity
  have h1 : s / 3 ≤ D * e := by
    calc s / 3 = D * (1 / s / 3) := by rw [← hD]; field_simp
      _ ≤ D * e := mul_le_mul_of_nonneg_left he hD0
  have h0 : 0 ≤ D * e := by
    have : 0 ≤ s / 3 := by positivity
    linarith
  have hq := Real.quadratic_le_exp_of_nonneg h0
  have h2 : s / 3 * (s / 3) ≤ D * e * (D * e) :=
    mul_self_le_mul_self (by positivity) h1
  have h3 : s / 3 * (s / 3) = D / 9 := by rw [← hD]; ring
  nlinarith

lemma four_le : (4 : ℝ) ≤ Real.exp 2 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

lemma moment_lb (d : ℕ) (hd : 1 ≤ d) :
    Real.exp ((d : ℝ) ^ 2 / 324 - 2 * d) ≤ moment d d 1 1 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs1 : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.2 hd1
  have hs0 : 0 < Real.sqrt (d : ℝ) := by linarith
  have hdev : (d : ℝ) / 18 ≤ deviation d 1 (fun _ : Fin d => true) := by
    unfold deviation
    simp only [if_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply real_core (d : ℝ) (Real.sqrt (d : ℝ)) _ hs1 (Real.mul_self_sqrt hdpos.le)
    have := erf_lb (1 / Real.sqrt (d : ℝ)) (by positivity) ((div_le_one hs0).2 hs1)
    exact this
  have hterm : Real.exp (((1 : ℕ) : ℝ) * deviation d 1 (fun _ : Fin d => true)
        * deviation d 1 (fun _ : Fin d => true)) ≤
      ∑ z : Fin d → Bool, ∑ w : Fin d → Bool,
        Real.exp (((1 : ℕ) : ℝ) * deviation d 1 z * deviation d 1 w) := by
    calc _ ≤ ∑ w : Fin d → Bool, Real.exp (((1 : ℕ) : ℝ)
            * deviation d 1 (fun _ : Fin d => true) * deviation d 1 w) :=
          Finset.single_le_sum (f := fun w : Fin d → Bool => Real.exp (((1 : ℕ) : ℝ)
            * deviation d 1 (fun _ : Fin d => true) * deviation d 1 w))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ _)
      _ ≤ _ :=
          Finset.single_le_sum (f := fun z : Fin d → Bool => ∑ w : Fin d → Bool,
            Real.exp (((1 : ℕ) : ℝ) * deviation d 1 z * deviation d 1 w))
            (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ _)
  have hsq : (d : ℝ) ^ 2 / 324 ≤ ((1 : ℕ) : ℝ) * deviation d 1 (fun _ : Fin d => true)
        * deviation d 1 (fun _ : Fin d => true) := by
    have := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (d : ℝ) / 18) hdev
    rw [Nat.cast_one, one_mul]
    nlinarith
  have h4 : (4 : ℝ) ^ d ≤ Real.exp ((d : ℝ) * 2) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) four_le d
  unfold moment
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp ((d : ℝ) ^ 2 / 324 - 2 * d) * (4 : ℝ) ^ d
      ≤ Real.exp ((d : ℝ) ^ 2 / 324 - 2 * d) * Real.exp ((d : ℝ) * 2) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) ^ 2 / 324) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 hsq
    _ ≤ _ := hterm

end OMA.P_mo_315732

open OMA.S_mo_315732 OMA.P_mo_315732 Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315732.main) := by
  rintro ⟨C, _, h⟩
  have h1 := h 1 1 one_pos le_rfl le_rfl (fun d => d) (fun d hd => ⟨hd, le_rfl⟩) (by
    have e : (fun d : ℕ => ((d : ℕ) : ℝ) / Real.sqrt (d : ℝ)) = fun d : ℕ => Real.sqrt (d : ℝ) := by
      funext d
      exact Real.div_sqrt
    rw [e]
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h1
  obtain ⟨M, hM⟩ := exists_nat_gt C
  have hd := hN (max N (max M 972)) (le_max_left _ _)
  generalize hdd : max N (max M 972) = d at hd
  have hd972 : 972 ≤ d := by omega
  have hdM : M ≤ d := by omega
  have hdR : (972 : ℝ) ≤ d := by exact_mod_cast hd972
  have hCd : C < d := lt_of_lt_of_le hM (by exact_mod_cast hdM)
  have hlb := moment_lb d (by omega)
  have hrhs : C * (1 : ℝ) ^ 4 * ((1 : ℕ) : ℝ) ^ 2 / (d : ℝ) ^ 2 * (d : ℝ) ^ 2 = C := by
    have : (d : ℝ) ≠ 0 := by linarith
    field_simp
    simp
  simp only [hrhs] at hd
  have hlt : C < (d : ℝ) ^ 2 / 324 - 2 * d := by nlinarith
  have := Real.exp_lt_exp.2 hlt
  linarith
