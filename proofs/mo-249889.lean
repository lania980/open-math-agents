import OMAStatements.S_mo_249889
import Mathlib

open OMA.S_mo_249889

namespace OMA.P249889

lemma shift_sum (g : ℕ → ℝ) (e N : ℕ) :
    ∑ i ∈ Finset.Icc (e + 1) (N + 1), g i = ∑ i ∈ Finset.Icc e N, g (i + 1) := by
  refine Finset.sum_nbij' (fun i => i - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    show i - 1 + 1 = i
    omega
  · intro i hi
    show i + 1 - 1 = i
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    have h : i - 1 + 1 = i := by omega
    show g i = g (i - 1 + 1)
    rw [h]

lemma tail_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e N : ℕ) :
    0 ≤ ∑ i ∈ Finset.Icc e N, (N.choose i : ℝ) * (1 - p) ^ i * p ^ (N - i) := by
  have hq : 0 ≤ 1 - p := by linarith
  apply Finset.sum_nonneg
  intro i _
  positivity

lemma tail_step (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e N : ℕ) :
    ∑ i ∈ Finset.Icc (e + 1) (N + 1),
        ((N + 1).choose i : ℝ) * (1 - p) ^ i * p ^ (N + 1 - i)
      ≤ ∑ i ∈ Finset.Icc e N, (N.choose i : ℝ) * (1 - p) ^ i * p ^ (N - i) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hfn : ∀ i : ℕ, 0 ≤ (N.choose i : ℝ) * (1 - p) ^ i * p ^ (N - i) := by
    intro i
    positivity
  have hz : (N.choose (N + 1) : ℝ) * (1 - p) ^ (N + 1) * p ^ (N - (N + 1)) = 0 := by
    rw [Nat.choose_succ_self]
    simp
  rw [shift_sum (fun i => ((N + 1).choose i : ℝ) * (1 - p) ^ i * p ^ (N + 1 - i)) e N]
  have h1 : ∀ i ∈ Finset.Icc e N,
      ((N + 1).choose (i + 1) : ℝ) * (1 - p) ^ (i + 1) * p ^ (N + 1 - (i + 1))
        = (1 - p) * ((N.choose i : ℝ) * (1 - p) ^ i * p ^ (N - i))
          + p * ((N.choose (i + 1) : ℝ) * (1 - p) ^ (i + 1) * p ^ (N - (i + 1))) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [Nat.choose_succ_succ, Nat.cast_add]
    have e1 : N + 1 - (i + 1) = N - i := by omega
    rw [e1]
    rcases Nat.lt_or_ge i N with h | h
    · have e2 : N - i = (N - (i + 1)) + 1 := by omega
      rw [e2, pow_succ, pow_succ]
      ring
    · have e3 : i = N := by omega
      rw [e3, Nat.choose_succ_self, Nat.choose_self, Nat.sub_self]
      simp
      ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ i ∈ Finset.Icc e N,
        (N.choose (i + 1) : ℝ) * (1 - p) ^ (i + 1) * p ^ (N - (i + 1))
      ≤ ∑ i ∈ Finset.Icc e N, (N.choose i : ℝ) * (1 - p) ^ i * p ^ (N - i) := by
    rw [← shift_sum (fun i => (N.choose i : ℝ) * (1 - p) ^ i * p ^ (N - i)) e N]
    have h3 : ∑ i ∈ Finset.Icc e N, (N.choose i : ℝ) * (1 - p) ^ i * p ^ (N - i)
        = ∑ i ∈ Finset.Icc e (N + 1), (N.choose i : ℝ) * (1 - p) ^ i * p ^ (N - i) := by
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_Icc] at hx ⊢
        omega
      · intro x hx hx'
        simp only [Finset.mem_Icc] at hx hx'
        have hxN : x = N + 1 := by omega
        rw [hxN]
        exact hz
    rw [h3]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    · intro i _ _
      exact hfn i
  have h4 := mul_le_mul_of_nonneg_left h2 hp0
  nlinarith [h4]

lemma charge_nonneg (a b p : ℝ) (n e : ℕ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : 0 ≤ charge a b p n e := by
  unfold charge
  have ht := tail_nonneg p hp0 hp1 e (n + e)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  apply div_nonneg
  · exact mul_nonneg hb.le ht
  · apply mul_nonneg <;> linarith

lemma charge_step (a b p : ℝ) (n e : ℕ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hen : 0 < e + n) : charge a b p n (e + 1) ≤ charge a b p n e := by
  unfold charge
  have ht := tail_nonneg p hp0 hp1 e (n + e)
  have ht' := tail_nonneg p hp0 hp1 (e + 1) (n + e + 1)
  have hs := tail_step p hp0 hp1 e (n + e)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have hen' : (0 : ℝ) < (e : ℝ) + (n : ℝ) := by exact_mod_cast hen
  have hD : 0 < ((e : ℝ) + a) * ((e : ℝ) + (n : ℝ)) := by
    apply mul_pos <;> linarith
  have hD' : ((e : ℝ) + a) * ((e : ℝ) + (n : ℝ))
      ≤ (((e + 1 : ℕ) : ℝ) + a) * (((e + 1 : ℕ) : ℝ) + (n : ℝ)) := by
    push_cast
    nlinarith
  rw [show n + (e + 1) = n + e + 1 from rfl]
  calc b * (∑ i ∈ Finset.Icc (e + 1) (n + e + 1),
          ((n + e + 1).choose i : ℝ) * (1 - p) ^ i * p ^ (n + e + 1 - i))
          / ((((e + 1 : ℕ) : ℝ) + a) * (((e + 1 : ℕ) : ℝ) + (n : ℝ)))
        ≤ b * (∑ i ∈ Finset.Icc e (n + e),
          ((n + e).choose i : ℝ) * (1 - p) ^ i * p ^ (n + e - i))
          / ((((e + 1 : ℕ) : ℝ) + a) * (((e + 1 : ℕ) : ℝ) + (n : ℝ))) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hs hb.le
        · exact le_trans hD.le hD'
    _ ≤ b * (∑ i ∈ Finset.Icc e (n + e),
          ((n + e).choose i : ℝ) * (1 - p) ^ i * p ^ (n + e - i))
          / (((e : ℝ) + a) * ((e : ℝ) + (n : ℝ))) := by
        apply div_le_div_of_nonneg_left
        · exact mul_nonneg hb.le ht
        · exact hD
        · exact hD'

lemma charge_anti (a b p : ℝ) (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (e₁ e₂ : ℕ) (hen : 0 < e₁ + n) (h : e₁ ≤ e₂) :
    charge a b p n e₂ ≤ charge a b p n e₁ := by
  induction e₂, h using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
    exact le_trans (charge_step a b p n m ha hb hp0 hp1 (by omega)) ih

lemma grid_pt (k m U : ℕ) (hk : 0 < k) (hm : m ≤ U) :
    ∃ r ∈ grid k (Nat.log 2 U + 1), m ≤ r ∧ k * r ≤ (k + 1) * m := by
  by_cases h : m < 2 * k + 2
  · refine ⟨m, ?_, le_refl _, by nlinarith⟩
    unfold grid
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(0, m), ⟨by omega, h⟩, by simp⟩
  · rw [not_lt] at h
    have hkm : k ≤ m := by omega
    have hmk : 0 < m / k := Nat.div_pos hkm hk
    obtain ⟨i, hi⟩ : ∃ i, i = Nat.log 2 (m / k) := ⟨_, rfl⟩
    have h1 : 2 ^ i ≤ m / k := by
      rw [hi]
      exact Nat.pow_log_le_self 2 (by omega)
    have h2 : m / k < 2 ^ (i + 1) := by
      rw [hi]
      exact Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : k * 2 ^ i ≤ m :=
      le_trans (Nat.mul_le_mul_left k h1) (Nat.mul_div_le m k)
    have h4 : m < 2 ^ (i + 1) * k := (Nat.div_lt_iff_lt_mul hk).mp h2
    have hpos : 0 < 2 ^ i := by positivity
    obtain ⟨j, hj⟩ : ∃ j, j = (m + 2 ^ i - 1) / 2 ^ i := ⟨_, rfl⟩
    have h5 : m + 2 ^ i - 1 < 2 ^ i * (j + 1) := by
      rw [hj]
      exact Nat.lt_mul_div_succ (m + 2 ^ i - 1) hpos
    have h6 : 2 ^ i * j ≤ m + 2 ^ i - 1 := by
      rw [hj]
      exact Nat.mul_div_le _ _
    have e5 : 2 ^ i * (j + 1) = 2 ^ i * j + 2 ^ i := by ring
    have e4 : 2 ^ (i + 1) * k = 2 * (k * 2 ^ i) := by ring
    have h7 : j < 2 * k + 2 := by
      by_contra hc
      rw [not_lt] at hc
      have h8 : 2 ^ i * (2 * k + 2) ≤ 2 ^ i * j := Nat.mul_le_mul_left _ hc
      have e6 : 2 ^ i * (2 * k + 2) = 2 * (k * 2 ^ i) + 2 * 2 ^ i := by ring
      omega
    have h9 : 2 ^ i ≤ U := by
      have : 2 ^ i ≤ k * 2 ^ i := Nat.le_mul_of_pos_left _ hk
      omega
    have h10 : i ≤ Nat.log 2 U := Nat.le_log_of_pow_le (by norm_num) h9
    refine ⟨2 ^ i * j, ?_, by omega, ?_⟩
    · unfold grid
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
      exact ⟨(i, j), ⟨by omega, h7⟩, rfl⟩
    · have h11 : 2 ^ i * j + 1 ≤ m + 2 ^ i := by omega
      nlinarith

end OMA.P249889

open OMA.P249889 in
theorem OMA.solution : type_of% @OMA.S_mo_249889.main := by
  intro a b p s c n L k ha hb hp0 hp1 hs hLn hk F U d
  have hF : ∀ e, F e = charge a b p n e + s * e + c := fun e => rfl
  have hU : U = L + ⌊charge a b p n L / s⌋₊ := rfl
  have hd : d = Nat.log 2 U + 1 := rfl
  have hC0 : ∀ e, 0 ≤ charge a b p n e := fun e =>
    charge_nonneg a b p n e ha hb hp0 hp1
  have hLU : L ≤ U := by omega
  have part2 : ∀ e > U, F L < F e := by
    intro e he
    have h1 : charge a b p n L / s < (⌊charge a b p n L / s⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : charge a b p n L < ((⌊charge a b p n L / s⌋₊ : ℝ) + 1) * s :=
      (div_lt_iff₀ hs).mp h1
    have h3 : (U : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast he
    have h4 : (U : ℝ) = (L : ℝ) + (⌊charge a b p n L / s⌋₊ : ℝ) := by
      rw [hU]
      push_cast
      ring
    have h5 : s * ((U : ℝ) + 1) ≤ s * (e : ℝ) := mul_le_mul_of_nonneg_left h3 hs.le
    rw [hF, hF]
    rw [h4] at h5
    nlinarith [hC0 e]
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.Icc L U) F
    ⟨L, Finset.mem_Icc.mpr ⟨le_refl _, hLU⟩⟩
  have hmL : L ≤ m := (Finset.mem_Icc.mp hm).1
  have hmU : m ≤ U := (Finset.mem_Icc.mp hm).2
  have hglob : ∀ e ≥ L, F m ≤ F e := by
    intro e he
    rcases le_or_gt e U with h | h
    · exact hmin e (Finset.mem_Icc.mpr ⟨he, h⟩)
    · exact le_of_lt (lt_of_le_of_lt
        (hmin L (Finset.mem_Icc.mpr ⟨le_refl _, hLU⟩)) (part2 e h))
  refine ⟨⟨m, hm, hglob⟩, part2, ?_, ?_⟩
  · unfold grid
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  · obtain ⟨r, hr, hmr, hkr⟩ := grid_pt k m U hk hmU
    rw [hd]
    refine ⟨r, hr, le_trans hmL hmr, ?_⟩
    intro e he
    have hCr : charge a b p n r ≤ charge a b p n m :=
      charge_anti a b p n ha hb hp0 hp1 m r (by omega) hmr
    have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hkr' : (k : ℝ) * (r : ℝ) ≤ ((k : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hkr
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hik : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have hr' : (r : ℝ) ≤ (1 + 1 / (k : ℝ)) * (m : ℝ) := by
      have e1 : (1 + 1 / (k : ℝ)) * (m : ℝ) = (((k : ℝ) + 1) * (m : ℝ)) / (k : ℝ) := by
        field_simp
      rw [e1, le_div_iff₀ hk']
      linarith
    have h1 : F m ≤ F e := hglob e he
    have h2 : (1 + 1 / (k : ℝ)) * (F m - c) ≤ (1 + 1 / (k : ℝ)) * (F e - c) := by
      apply mul_le_mul_of_nonneg_left
      · linarith
      · linarith
    have h3 : s * (r : ℝ) ≤ s * ((1 + 1 / (k : ℝ)) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hr' hs.le
    have h4 : 0 ≤ 1 / (k : ℝ) * charge a b p n m := mul_nonneg hik.le (hC0 m)
    refine le_trans ?_ h2
    rw [hF, hF]
    nlinarith
