import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R2
import Mathlib

namespace GenVN

open Finset Real

/-- One-step Cauchy-Schwarz elimination of a bounded factor `g i x` from a linear-form sum on `ZMod q`. -/
lemma elim_one_factor {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (g : ι → ZMod q → ℝ) (H : ι → ZMod q → ZMod q → ℝ)
    (hg : ∀ i x, |g i x| ≤ 1) :
    (∑ i : ι, ∑ x : ZMod q, ∑ d : ZMod q, g i x * H i x d) ^ 2 ≤
      (Fintype.card ι : ℝ) * (q : ℝ) *
        ∑ i : ι, ∑ h : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q, H i x d * H i x (d + h) := by
  let B (i : ι) (x : ZMod q) : ℝ := ∑ d : ZMod q, H i x d
  have hrew : (∑ i : ι, ∑ x : ZMod q, ∑ d : ZMod q, g i x * H i x d) =
      ∑ i : ι, ∑ x : ZMod q, g i x * B i x := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
  have habs : |∑ i : ι, ∑ x : ZMod q, g i x * B i x| ≤ ∑ i : ι, ∑ x : ZMod q, |B i x| := by
    calc |∑ i : ι, ∑ x : ZMod q, g i x * B i x|
        ≤ ∑ i : ι, |∑ x : ZMod q, g i x * B i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ x : ZMod q, |g i x * B i x| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ x : ZMod q, |B i x| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul]
          calc |g i x| * |B i x| ≤ 1 * |B i x| := mul_le_mul_of_nonneg_right (hg i x) (abs_nonneg _)
            _ = |B i x| := one_mul _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ZMod q))
    (fun _ => (1 : ℝ)) (fun p => |B p.1 p.2|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_mul, sq_abs] at hcs
  have hp1 : ∑ p : ι × ZMod q, |B p.1 p.2| = ∑ i : ι, ∑ x : ZMod q, |B i x| :=
    Fintype.sum_prod_type _
  have hp2 : ∑ p : ι × ZMod q, (B p.1 p.2) ^ 2 = ∑ i : ι, ∑ x : ZMod q, (B i x) ^ 2 :=
    Fintype.sum_prod_type _
  rw [hp1, hp2] at hcs
  have hB2 : ∑ i : ι, ∑ x : ZMod q, (B i x) ^ 2 =
      ∑ i : ι, ∑ h : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q, H i x d * H i x (d + h) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ x : ZMod q, (B i x) ^ 2 = ∑ h : ZMod q, ∑ d : ZMod q, H i x d * H i x (d + h) := by
      intro x
      dsimp only [B]
      rw [sq, Finset.sum_mul]
      trans ∑ d : ZMod q, ∑ h : ZMod q, H i x d * H i x (d + h)
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        exact (Equiv.sum_comp (Equiv.addLeft d) (fun d' => H i x d * H i x d')).symm
      · exact Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hrew, ← sq_abs]
  calc |∑ i : ι, ∑ x : ZMod q, g i x * B i x| ^ 2
      ≤ (∑ i : ι, ∑ x : ZMod q, |B i x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (Fintype.card ι : ℝ) * (q : ℝ) * ∑ i : ι, ∑ x : ZMod q, (B i x) ^ 2 := hcs
    _ = (Fintype.card ι : ℝ) * (q : ℝ) *
          ∑ i : ι, ∑ h : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q, H i x d * H i x (d + h) := by rw [hB2]

lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Generalized von Neumann `U^3` inequality for 4-term linear patterns on `ZMod q` (`q` prime). -/
lemma gvN_4 (q : ℕ) [Fact q.Prime] (u₀ u₁ u₂ u₃ : ZMod q)
    (h0 : u₃ - u₀ ≠ 0) (h1 : u₃ - u₁ ≠ 0) (h2 : u₃ - u₂ ≠ 0)
    (g₀ g₁ g₂ f : ZMod q → ℝ)
    (hg₀ : ∀ x, |g₀ x| ≤ 1) (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1) :
    (∑ x : ZMod q, ∑ d : ZMod q,
        g₀ (x + u₀ * d) * g₁ (x + u₁ * d) * g₂ (x + u₂ * d) * f (x + u₃ * d)) ^ 8 ≤
      (q : ℝ) ^ 12 *
        ∑ x : ZMod q, ∑ k₁ : ZMod q, ∑ k₂ : ZMod q, ∑ k₃ : ZMod q,
          f x * f (x + k₁) * f (x + k₂) * f (x + k₁ + k₂) *
          f (x + k₃) * f (x + k₁ + k₃) * f (x + k₂ + k₃) * f (x + k₁ + k₂ + k₃) := by
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  let T : ℝ := ∑ x : ZMod q, ∑ d : ZMod q,
    g₀ (x + u₀ * d) * g₁ (x + u₁ * d) * g₂ (x + u₂ * d) * f (x + u₃ * d)
  -- Step 1: Shift x ↦ x - u₀ * d and eliminate g₀
  let G₁ (h₁ x : ZMod q) : ℝ := g₁ x * g₁ (x + (u₁ - u₀) * h₁)
  let G₂ (h₁ x : ZMod q) : ℝ := g₂ x * g₂ (x + (u₂ - u₀) * h₁)
  let F₁ (h₁ x : ZMod q) : ℝ := f x * f (x + (u₃ - u₀) * h₁)
  let S₁ : ℝ := ∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    G₁ h₁ (x + (u₁ - u₀) * d) * G₂ h₁ (x + (u₂ - u₀) * d) * F₁ h₁ (x + (u₃ - u₀) * d)
  have hStep1 : T ^ 2 ≤ (q : ℝ) * S₁ := by
    have hT : T = ∑ _i : Unit, ∑ x : ZMod q, ∑ d : ZMod q,
        g₀ x * (g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) * f (x + (u₃ - u₀) * d)) := by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      dsimp only [T]
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q,
          g₀ x * (g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) * f (x + (u₃ - u₀) * d))
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight (u₀ * d))
          (fun x => g₀ (x + u₀ * d) * g₁ (x + u₁ * d) * g₂ (x + u₂ * d) * f (x + u₃ * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        have a0 : (Equiv.subRight (u₀ * d)) x + u₀ * d = x := by change x - u₀ * d + u₀ * d = x; ring
        have a1 : (Equiv.subRight (u₀ * d)) x + u₁ * d = x + (u₁ - u₀) * d := by change x - u₀ * d + u₁ * d = _; ring
        have a2 : (Equiv.subRight (u₀ * d)) x + u₂ * d = x + (u₂ - u₀) * d := by change x - u₀ * d + u₂ * d = _; ring
        have a3 : (Equiv.subRight (u₀ * d)) x + u₃ * d = x + (u₃ - u₀) * d := by change x - u₀ * d + u₃ * d = _; ring
        rw [a0, a1, a2, a3]
        ring
      · exact Finset.sum_comm
    have hel := elim_one_factor (ι := Unit) (fun _ x => g₀ x)
      (fun _ x d => g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) * f (x + (u₃ - u₀) * d))
      (fun _ x => hg₀ x)
    rw [← hT] at hel
    simp only [Fintype.card_unit, Nat.cast_one, one_mul, Finset.univ_unique, Finset.sum_singleton] at hel
    have hEq : (∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          (g₁ (x + (u₁ - u₀) * d) * g₂ (x + (u₂ - u₀) * d) * f (x + (u₃ - u₀) * d)) *
          (g₁ (x + (u₁ - u₀) * (d + h₁)) * g₂ (x + (u₂ - u₀) * (d + h₁)) * f (x + (u₃ - u₀) * (d + h₁)))) = S₁ := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [G₁, G₂, F₁]
      have b1 : x + (u₁ - u₀) * (d + h₁) = x + (u₁ - u₀) * d + (u₁ - u₀) * h₁ := by ring
      have b2 : x + (u₂ - u₀) * (d + h₁) = x + (u₂ - u₀) * d + (u₂ - u₀) * h₁ := by ring
      have b3 : x + (u₃ - u₀) * (d + h₁) = x + (u₃ - u₀) * d + (u₃ - u₀) * h₁ := by ring
      rw [b1, b2, b3]
      ring
    rwa [hEq] at hel
  -- Step 2: Shift x ↦ x - (u₁ - u₀) * d and eliminate G₁
  let G₂' (h₁ h₂ x : ZMod q) : ℝ := G₂ h₁ x * G₂ h₁ (x + (u₂ - u₁) * h₂)
  let F₂ (h₁ h₂ x : ZMod q) : ℝ := F₁ h₁ x * F₁ h₁ (x + (u₃ - u₁) * h₂)
  let S₂ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    G₂' h₁ h₂ (x + (u₂ - u₁) * d) * F₂ h₁ h₂ (x + (u₃ - u₁) * d)
  have hStep2 : S₁ ^ 2 ≤ (q : ℝ) ^ 2 * S₂ := by
    have hS₁ : S₁ = ∑ h₁ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
        G₁ h₁ x * (G₂ h₁ (x + (u₂ - u₁) * d) * F₁ h₁ (x + (u₃ - u₁) * d)) := by
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q,
          G₁ h₁ x * (G₂ h₁ (x + (u₂ - u₁) * d) * F₁ h₁ (x + (u₃ - u₁) * d))
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight ((u₁ - u₀) * d))
          (fun x => G₁ h₁ (x + (u₁ - u₀) * d) * G₂ h₁ (x + (u₂ - u₀) * d) * F₁ h₁ (x + (u₃ - u₀) * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        have a1 : (Equiv.subRight ((u₁ - u₀) * d)) x + (u₁ - u₀) * d = x := by change x - _ + _ = x; ring
        have a2 : (Equiv.subRight ((u₁ - u₀) * d)) x + (u₂ - u₀) * d = x + (u₂ - u₁) * d := by change x - _ + _ = _; ring
        have a3 : (Equiv.subRight ((u₁ - u₀) * d)) x + (u₃ - u₀) * d = x + (u₃ - u₁) * d := by change x - _ + _ = _; ring
        rw [a1, a2, a3]
        ring
      · exact Finset.sum_comm
    have hel := elim_one_factor (ι := ZMod q) G₁
      (fun h₁ x d => G₂ h₁ (x + (u₂ - u₁) * d) * F₁ h₁ (x + (u₃ - u₁) * d))
      (fun h₁ x => abs_mul_le_one (hg₁ x) (hg₁ _))
    rw [← hS₁] at hel
    rw [ZMod.card, ← sq] at hel
    have hEq : (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          (G₂ h₁ (x + (u₂ - u₁) * d) * F₁ h₁ (x + (u₃ - u₁) * d)) *
          (G₂ h₁ (x + (u₂ - u₁) * (d + h₂)) * F₁ h₁ (x + (u₃ - u₁) * (d + h₂)))) = S₂ := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [G₂', F₂]
      have b2 : x + (u₂ - u₁) * (d + h₂) = x + (u₂ - u₁) * d + (u₂ - u₁) * h₂ := by ring
      have b3 : x + (u₃ - u₁) * (d + h₂) = x + (u₃ - u₁) * d + (u₃ - u₁) * h₂ := by ring
      rw [b2, b3]
      ring
    rwa [hEq] at hel
  -- Step 3: Shift x ↦ x - (u₂ - u₁) * d and eliminate G₂'
  let F₃ (h₁ h₂ h₃ x : ZMod q) : ℝ := F₂ h₁ h₂ x * F₂ h₁ h₂ (x + (u₃ - u₂) * h₃)
  let S₃ : ℝ := ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
    F₃ h₁ h₂ h₃ (x + (u₃ - u₂) * d)
  have hStep3 : S₂ ^ 2 ≤ (q : ℝ) ^ 3 * S₃ := by
    have hS₂ : S₂ = ∑ p : ZMod q × ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
        G₂' p.1 p.2 x * F₂ p.1 p.2 (x + (u₃ - u₂) * d) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ d : ZMod q, ∑ x : ZMod q, G₂' h₁ h₂ x * F₂ h₁ h₂ (x + (u₃ - u₂) * d)
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hsh := (Equiv.sum_comp (Equiv.subRight ((u₂ - u₁) * d))
          (fun x => G₂' h₁ h₂ (x + (u₂ - u₁) * d) * F₂ h₁ h₂ (x + (u₃ - u₁) * d))).symm
        rw [hsh]
        refine Finset.sum_congr rfl fun x _ => ?_
        have a2 : (Equiv.subRight ((u₂ - u₁) * d)) x + (u₂ - u₁) * d = x := by change x - _ + _ = x; ring
        have a3 : (Equiv.subRight ((u₂ - u₁) * d)) x + (u₃ - u₁) * d = x + (u₃ - u₂) * d := by change x - _ + _ = _; ring
        rw [a2, a3]
      · exact Finset.sum_comm
    have hel := elim_one_factor (ι := ZMod q × ZMod q) (fun p x => G₂' p.1 p.2 x)
      (fun p x d => F₂ p.1 p.2 (x + (u₃ - u₂) * d))
      (fun p x => abs_mul_le_one (abs_mul_le_one (hg₂ _) (hg₂ _)) (abs_mul_le_one (hg₂ _) (hg₂ _)))
    rw [← hS₂] at hel
    have hcard : (Fintype.card (ZMod q × ZMod q) : ℝ) * (q : ℝ) = (q : ℝ) ^ 3 := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]; ring
    rw [hcard, Fintype.sum_prod_type] at hel
    have hEq : (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q, ∑ d : ZMod q,
          F₂ h₁ h₂ (x + (u₃ - u₂) * d) * F₂ h₁ h₂ (x + (u₃ - u₂) * (d + h₃))) = S₃ := by
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      dsimp only [F₃]
      have b3 : x + (u₃ - u₂) * (d + h₃) = x + (u₃ - u₂) * d + (u₃ - u₂) * h₃ := by ring
      rw [b3]
    rwa [hEq] at hel
  -- Step 4: Evaluate S₃ = q * U^3(f) by reindexing x and scaling h₁, h₂, h₃ by units
  have hS₃ : S₃ = (q : ℝ) * ∑ x : ZMod q, ∑ k₁ : ZMod q, ∑ k₂ : ZMod q, ∑ k₃ : ZMod q,
      f x * f (x + k₁) * f (x + k₂) * f (x + k₁ + k₂) *
      f (x + k₃) * f (x + k₁ + k₃) * f (x + k₂ + k₃) * f (x + k₁ + k₂ + k₃) := by
    have hd_drop : S₃ = (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q,
        F₃ h₁ h₂ h₃ x := by
      dsimp only [S₃]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₃ _ => ?_
      rw [Finset.sum_comm]
      have hconst : ∀ d : ZMod q, ∑ x : ZMod q, F₃ h₁ h₂ h₃ (x + (u₃ - u₂) * d) =
          ∑ x : ZMod q, F₃ h₁ h₂ h₃ x := fun d =>
        Equiv.sum_comp (Equiv.addRight ((u₃ - u₂) * d)) (fun x => F₃ h₁ h₂ h₃ x)
      simp_rw [hconst]
      simp [ZMod.card]
    rw [hd_drop]
    congr 1
    let e0 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₃ - u₀) h0
    let e1 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₃ - u₁) h1
    let e2 : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (u₃ - u₂) h2
    have hre : (∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q, F₃ h₁ h₂ h₃ x) =
        ∑ k₁ : ZMod q, ∑ k₂ : ZMod q, ∑ k₃ : ZMod q, ∑ x : ZMod q,
          f x * f (x + k₁) * f (x + k₂) * f (x + k₁ + k₂) *
          f (x + k₃) * f (x + k₁ + k₃) * f (x + k₂ + k₃) * f (x + k₁ + k₂ + k₃) := by
      symm
      rw [← Equiv.sum_comp e0]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [← Equiv.sum_comp e1]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [← Equiv.sum_comp e2]
      refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ => ?_
      simp only [F₃, F₂, F₁, e0, e1, e2, Equiv.mulLeft₀_apply]
      have s1 : x + (u₃ - u₁) * h₂ + (u₃ - u₀) * h₁ = x + (u₃ - u₀) * h₁ + (u₃ - u₁) * h₂ := by ring
      have s2 : x + (u₃ - u₂) * h₃ + (u₃ - u₀) * h₁ = x + (u₃ - u₀) * h₁ + (u₃ - u₂) * h₃ := by ring
      have s3 : x + (u₃ - u₂) * h₃ + (u₃ - u₁) * h₂ = x + (u₃ - u₁) * h₂ + (u₃ - u₂) * h₃ := by ring
      have s4 : x + (u₃ - u₂) * h₃ + (u₃ - u₁) * h₂ + (u₃ - u₀) * h₁ =
          x + (u₃ - u₀) * h₁ + (u₃ - u₁) * h₂ + (u₃ - u₂) * h₃ := by ring
      rw [s4, s3, s2, s1]
      ring
    rw [hre]
    -- Move x to outermost sum
    trans ∑ x : ZMod q, ∑ k₁ : ZMod q, ∑ k₂ : ZMod q, ∑ k₃ : ZMod q,
        f x * f (x + k₁) * f (x + k₂) * f (x + k₁ + k₂) *
        f (x + k₃) * f (x + k₁ + k₃) * f (x + k₂ + k₃) * f (x + k₁ + k₂ + k₃)
    · symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [Finset.sum_comm]
    · rfl
  -- Combine Steps 1, 2, 3, 4
  have hT4 : T ^ 4 ≤ (q : ℝ) ^ 4 * S₂ := by
    have h1 := pow_le_pow_left₀ (sq_nonneg T) hStep1 2
    calc T ^ 4 = (T ^ 2) ^ 2 := by ring
      _ ≤ ((q : ℝ) * S₁) ^ 2 := h1
      _ = (q : ℝ) ^ 2 * S₁ ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * S₂) := mul_le_mul_of_nonneg_left hStep2 (sq_nonneg _)
      _ = (q : ℝ) ^ 4 * S₂ := by ring
  have hT8 : T ^ 8 ≤ (q : ℝ) ^ 11 * S₃ := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ T ^ 4) hT4 2
    calc T ^ 8 = (T ^ 4) ^ 2 := by ring
      _ ≤ ((q : ℝ) ^ 4 * S₂) ^ 2 := h1
      _ = (q : ℝ) ^ 8 * S₂ ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 8 * ((q : ℝ) ^ 3 * S₃) := mul_le_mul_of_nonneg_left hStep3 (by positivity)
      _ = (q : ℝ) ^ 11 * S₃ := by ring
  rw [hS₃] at hT8
  calc T ^ 8 ≤ (q : ℝ) ^ 11 * ((q : ℝ) * ∑ x : ZMod q, ∑ k₁ : ZMod q, ∑ k₂ : ZMod q, ∑ k₃ : ZMod q,
        f x * f (x + k₁) * f (x + k₂) * f (x + k₁ + k₂) *
        f (x + k₃) * f (x + k₁ + k₃) * f (x + k₂ + k₃) * f (x + k₁ + k₂ + k₃)) := hT8
    _ = (q : ℝ) ^ 12 * ∑ x : ZMod q, ∑ k₁ : ZMod q, ∑ k₂ : ZMod q, ∑ k₃ : ZMod q,
        f x * f (x + k₁) * f (x + k₂) * f (x + k₁ + k₂) *
        f (x + k₃) * f (x + k₁ + k₃) * f (x + k₂ + k₃) * f (x + k₁ + k₂ + k₃) := by ring

lemma zmod_nat_ne_zero {q : ℕ} [Fact q.Prime] {m : ℕ} (hm0 : 0 < m) (hmq : m < q) :
    (m : ZMod q) ≠ 0 := by
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hmq, ZMod.val_zero] at hval
  omega

/-- Unconditional Generalized von Neumann `U^3` 4-AP counting bound on `ZMod q` (`q ≥ 5` prime). -/
lemma u3_gen_von_neumann_poly (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (E : Finset (ZMod q))
    (hfree : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) :
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8 ≤
      (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 *
        ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  intro α f
  let ind : ZMod q → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  have hind : ∀ x, |ind x| ≤ 1 := fun x => by
    dsimp only [ind]; by_cases hx : x ∈ E <;> simp [hx]
  have hcard_le : (E.card : ℝ) ≤ (q : ℝ) := by
    have hle : E.card ≤ Fintype.card (ZMod q) := Finset.card_le_univ E
    rw [ZMod.card] at hle; exact_mod_cast hle
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hα1 : α ≤ 1 := (div_le_one hqpos).mpr hcard_le
  have hsum_f : ∑ x : ZMod q, f x = 0 := by
    dsimp only [f, α]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have h1 : (∑ x : ZMod q, if x ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) := by
      simp [Finset.sum_ite_mem]
    rw [h1]
    field_simp [hqpos.ne']
    ring
  have hap4 : (∑ x : ZMod q, ∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) =
      (E.card : ℝ) := by
    have hinner : ∀ x : ZMod q,
        (∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod q)]
      · dsimp only [ind]; by_cases hx : x ∈ E <;> simp [hx]
      · intro d _ hd
        dsimp only [ind]
        by_cases h0 : x ∈ E
        · by_cases h1 : x + d ∈ E
          · by_cases h2 : x + 2 * d ∈ E
            · by_cases h3 : x + 3 * d ∈ E
              · exfalso
                refine hfree ⟨x, d, hd, fun i hi => ?_⟩
                rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
                · simpa using h0
                · simpa using h1
                · simpa [show ((2 : ℕ) : ZMod q) = 2 by norm_num] using h2
                · simpa [show ((3 : ℕ) : ZMod q) = 3 by norm_num] using h3
              · simp [h3]
            · simp [h2]
          · simp [h1]
        · simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    dsimp only [ind]
    simp [Finset.sum_ite_mem]
  let A0 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q, ind (x + 1 * d) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 0 * d)
  let A1 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q, (1 : ℝ) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 1 * d)
  let A2 : ℝ := ∑ x : ZMod q, ∑ d : ZMod q, (1 : ℝ) * (1 : ℝ) * ind (x + 3 * d) * f (x + 2 * d)
  have htele : (E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2 = A0 + α * A1 + α ^ 2 * A2 := by
    have hconst : α ^ 4 * (q : ℝ) ^ 2 = ∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 4 := by
      simp [ZMod.card]; ring
    have hlast : ∑ x : ZMod q, ∑ d : ZMod q, α ^ 3 * f (x + 3 * d) = 0 := by
      rw [Finset.sum_comm]
      have hin : ∀ d : ZMod q, ∑ x : ZMod q, α ^ 3 * f (x + 3 * d) = 0 := fun d => by
        rw [← Finset.mul_sum]
        have hs : ∑ x : ZMod q, f (x + 3 * d) = ∑ x : ZMod q, f x :=
          Equiv.sum_comp (Equiv.addRight (3 * d)) f
        rw [hs, hsum_f, mul_zero]
      simp [hin]
    rw [← hap4, hconst]
    have hcomb : (∑ x : ZMod q, ∑ d : ZMod q, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
        (∑ _x : ZMod q, ∑ _d : ZMod q, α ^ 4) =
      A0 + α * A1 + α ^ 2 * A2 + ∑ x : ZMod q, ∑ d : ZMod q, α ^ 3 * f (x + 3 * d) := by
      dsimp only [A0, A1, A2]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      have h0 : ind x = α + f x := by dsimp [ind, f]; ring
      have h1 : ind (x + d) = α + f (x + d) := by dsimp [ind, f]; ring
      have h2 : ind (x + 2 * d) = α + f (x + 2 * d) := by dsimp [ind, f]; ring
      have h3 : ind (x + 3 * d) = α + f (x + 3 * d) := by dsimp [ind, f]; ring
      simp only [zero_mul, one_mul, add_zero]
      rw [h0, h1, h2, h3]
      ring
    rw [hcomb, hlast, add_zero]
  let U3 : ℝ := ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have h1ne : (1 : ZMod q) ≠ 0 := by
    have h := zmod_nat_ne_zero (q := q) (m := 1) (by omega) (by omega)
    simpa using h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    have h := zmod_nat_ne_zero (q := q) (m := 2) (by omega) (by omega)
    simpa using h
  have h3ne : (3 : ZMod q) ≠ 0 := by
    have h := zmod_nat_ne_zero (q := q) (m := 3) (by omega) (by omega)
    simpa using h
  have hA0 : A0 ^ 8 ≤ (q : ℝ) ^ 12 * U3 :=
    gvN_4 q 1 2 3 0
      (by simp [h1ne]) (by simp [h2ne]) (by simp [h3ne])
      ind ind ind f hind hind hind
  have hA1 : A1 ^ 8 ≤ (q : ℝ) ^ 12 * U3 :=
    gvN_4 q 0 2 3 1
      (by simp [h1ne])
      (by rw [show (1 : ZMod q) - 2 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (by rw [show (1 : ZMod q) - 3 = -(2 : ZMod q) by ring]; exact neg_ne_zero.mpr h2ne)
      (fun _ => 1) ind ind f (fun _ => by norm_num) hind hind
  have hA2 : A2 ^ 8 ≤ (q : ℝ) ^ 12 * U3 :=
    gvN_4 q 0 1 3 2
      (by simp [h2ne])
      (by rw [show (2 : ZMod q) - 1 = (1 : ZMod q) by ring]; exact h1ne)
      (by rw [show (2 : ZMod q) - 3 = -(1 : ZMod q) by ring]; exact neg_ne_zero.mpr h1ne)
      (fun _ => 1) (fun _ => 1) ind f (fun _ => by norm_num) (fun _ => by norm_num) hind
  have habs_le : |(E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2| ≤ |A0| + |A1| + |A2| := by
    rw [htele]
    have h1 : |A0 + α * A1 + α ^ 2 * A2| ≤ |A0 + α * A1| + |α ^ 2 * A2| := abs_add_le _ _
    have h2 : |A0 + α * A1| ≤ |A0| + |α * A1| := abs_add_le _ _
    have ha1 : |α * A1| ≤ |A1| := by
      rw [abs_mul, abs_of_nonneg hα0]
      calc α * |A1| ≤ 1 * |A1| := mul_le_mul_of_nonneg_right hα1 (abs_nonneg _)
        _ = |A1| := one_mul _
    have ha2 : |α ^ 2 * A2| ≤ |A2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
      have hα2 : α ^ 2 ≤ 1 := by nlinarith
      calc α ^ 2 * |A2| ≤ 1 * |A2| := mul_le_mul_of_nonneg_right hα2 (abs_nonneg _)
        _ = |A2| := one_mul _
    linarith
  let M : ℝ := max |A0| (max |A1| |A2|)
  have hsum_le : |A0| + |A1| + |A2| ≤ 3 * M := by
    have m0 : |A0| ≤ M := le_max_left _ _
    have m1 : |A1| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have m2 : |A2| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hM8 : M ^ 8 ≤ (q : ℝ) ^ 12 * U3 := by
    have hpow : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x => by
      rw [show |x| ^ 8 = (|x| ^ 2) ^ 4 by ring, sq_abs]; ring
    rcases le_total |A1| |A2| with h12 | h21
    · have hmax2 : max |A1| |A2| = |A2| := max_eq_right h12
      rcases le_total |A0| |A2| with h02 | h20
      · have hM_eq : M = |A2| := by dsimp [M]; rw [hmax2, max_eq_right h02]
        rw [hM_eq, hpow]; exact hA2
      · have hM_eq : M = |A0| := by dsimp [M]; rw [hmax2, max_eq_left h20]
        rw [hM_eq, hpow]; exact hA0
    · have hmax2 : max |A1| |A2| = |A1| := max_eq_left h21
      rcases le_total |A0| |A1| with h01 | h10
      · have hM_eq : M = |A1| := by dsimp [M]; rw [hmax2, max_eq_right h01]
        rw [hM_eq, hpow]; exact hA1
      · have hM_eq : M = |A0| := by dsimp [M]; rw [hmax2, max_eq_left h10]
        rw [hM_eq, hpow]; exact hA0
  have h8 : ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8 ≤ (3 * M) ^ 8 := by
    have hle : |(E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2| ≤ 3 * M := le_trans habs_le hsum_le
    have hp := pow_le_pow_left₀ (abs_nonneg _) hle 8
    rwa [show |(E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2| ^ 8 =
        (|(E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2| ^ 2) ^ 4 by ring, sq_abs,
      show (((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 2) ^ 4 =
        ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8 by ring] at hp
  calc ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8
      ≤ (3 * M) ^ 8 := h8
    _ = (3 : ℝ) ^ 8 * M ^ 8 := by ring
    _ ≤ (3 : ℝ) ^ 8 * ((q : ℝ) ^ 12 * U3) := mul_le_mul_of_nonneg_left hM8 (by positivity)
    _ = (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 * U3 := by ring

/-- Generalized von Neumann `U^3` non-uniformity of 4-AP-free subsets of `ZMod q` (`q ≥ 5` prime). -/
lemma u3_gen_von_neumann_4ap_free (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (E : Finset (ZMod q))
    (hfree : ¬ ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod q) * d ∈ E) :
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (q : ℝ) →
    (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  intro α f hthresh
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hpoly := u3_gen_von_neumann_poly q hq5 E hfree
  have hE_eq : (E.card : ℝ) = α * (q : ℝ) := by dsimp [α]; field_simp [hqpos.ne']
  have hhalf : α * (q : ℝ) ≤ α ^ 4 * (q : ℝ) ^ 2 / 2 := by
    have hm : 2 * (α * (q : ℝ)) ≤ (α ^ 3 * (q : ℝ)) * (α * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hthresh (mul_nonneg hα0 hqpos.le)
    linarith
  have hdiff : α ^ 4 * (q : ℝ) ^ 2 / 2 ≤ -((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) := by
    rw [hE_eq]; linarith
  have hα4q2 : 0 ≤ α ^ 4 * (q : ℝ) ^ 2 := mul_nonneg (pow_nonneg hα0 4) (sq_nonneg _)
  have h8 : (α ^ 4 * (q : ℝ) ^ 2 / 2) ^ 8 ≤ ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8 := by
    have hp := pow_le_pow_left₀ (by linarith) hdiff 8
    have hneg : (-((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2)) ^ 8 = ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8 := by ring
    rwa [hneg] at hp
  have hmul : (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤
      (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 *
        ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    calc (3 : ℝ) ^ 8 * (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8)
        = (3 / 8 : ℝ) ^ 8 * (α ^ 4 * (q : ℝ) ^ 2) ^ 8 := by ring
      _ ≤ (1 / 2 : ℝ) ^ 8 * (α ^ 4 * (q : ℝ) ^ 2) ^ 8 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα4q2 8)
          norm_num
      _ = (α ^ 4 * (q : ℝ) ^ 2 / 2) ^ 8 := by ring
      _ ≤ ((E.card : ℝ) - α ^ 4 * (q : ℝ) ^ 2) ^ 8 := h8
      _ ≤ _ := hpoly
  exact le_of_mul_le_mul_left hmul (mul_pos (by norm_num) (pow_pos hqpos 12))

end GenVN


namespace GowersEngine

open Finset Real Complex
open scoped BigOperators ComplexConjugate

noncomputable def eChar (q : ℕ) (t : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ))

lemma eChar_zero (q : ℕ) : eChar q 0 = 1 := by
  simp [eChar]

lemma eChar_natCast (q : ℕ) [NeZero q] (n : ℕ) :
    eChar q (n : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)) := by
  unfold eChar
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hval : ((n : ZMod q).val : ℕ) = n % q := by simp [ZMod.val_natCast]
  rw [hval]
  have hdiv : (n : ℂ) = ((n % q : ℕ) : ℂ) + (q : ℂ) * ((n / q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have harg : 2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * ((n % q : ℕ) : ℂ) / (q : ℂ) +
      ((n / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hq]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eChar_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    eChar q (a + b) = eChar q a * eChar q b := by
  have ha : (a.val : ZMod q) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod q) = b := ZMod.natCast_zmod_val b
  have hab : ((a.val + b.val : ℕ) : ZMod q) = a + b := by
    push_cast
    rw [ha, hb]
  rw [← hab, eChar_natCast]
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma eChar_mul_conj (q : ℕ) [NeZero q] (t : ZMod q) :
    star (eChar q t) = eChar q (-t) := by
  have h1 : eChar q t * eChar q (-t) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have hnorm : ‖eChar q t‖ = 1 := by
    unfold eChar
    have harg : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ) =
        (((2 * Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h2 : eChar q t * star (eChar q t) = 1 := by
    rw [← ofReal_norm_sq, hnorm]
    simp
  have hne : eChar q t ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma eChar_norm (q : ℕ) (t : ZMod q) : ‖eChar q t‖ = 1 := by
  unfold eChar
  have harg : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma eChar_ne_one_of_ne_zero (q : ℕ) [NeZero q] {t : ZMod q} (ht : t ≠ 0) :
    eChar q t ≠ 1 := by
  unfold eChar
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : ((t.val : ℕ) : ℂ) = (k : ℂ) * (q : ℂ) := by
    have h1 : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := by
      have := (div_eq_iff hq).mp hk
      exact this
    have h2 : (2 * Real.pi * Complex.I) * ((t.val : ℕ) : ℂ) =
        (2 * Real.pi * Complex.I) * ((k : ℂ) * (q : ℂ)) := by
      calc (2 * Real.pi * Complex.I) * ((t.val : ℕ) : ℂ)
          = (k : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := h1
        _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (q : ℂ)) := by ring
    exact mul_left_cancel₀ hpi h2
  have hmul_int : (t.val : ℤ) = k * (q : ℤ) := by
    exact_mod_cast hmul
  have htpos : 0 < t.val := by
    by_contra h0
    have hz : t.val = 0 := by omega
    apply ht
    rw [← ZMod.natCast_zmod_val t, hz]
    simp
  have htlt : t.val < q := ZMod.val_lt t
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast NeZero.pos q
  have hkpos : 0 < k := by nlinarith
  have hk1 : 1 ≤ k := by omega
  nlinarith

lemma eChar_orthog (q : ℕ) [NeZero q] (t : ZMod q) :
    ∑ r : ZMod q, eChar q (t * r) = if t = 0 then (q : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp [eChar_zero, ZMod.card]
  · simp only [ht, if_false]
    have hshift : eChar q t * (∑ r : ZMod q, eChar q (t * r)) =
        ∑ r : ZMod q, eChar q (t * r) := by
      rw [Finset.mul_sum]
      calc ∑ r : ZMod q, eChar q t * eChar q (t * r)
          = ∑ r : ZMod q, eChar q (t * (r + 1)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← eChar_add]
            congr 1
            ring
        _ = ∑ r : ZMod q, eChar q (t * r) := by
            exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun r => eChar q (t * r))
    have hsub : (eChar q t - 1) * (∑ r : ZMod q, eChar q (t * r)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eChar_ne_one_of_ne_zero q ht))

lemma parseval_zmod (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 =
      (q : ℝ) * ∑ x : ZMod q, (g x) ^ 2 := by
  have hC : ((∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ x : ZMod q, (g x) ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm : ∀ r : ZMod q,
        ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) =
          ∑ x : ZMod q, ∑ y : ZMod q, ((g x : ℂ) * (g y : ℂ)) * eChar q ((x - y) * r) := by
      intro r
      rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
      have harg : (x - y) * r = x * r + -(y * r) := by ring
      rw [harg, eChar_add]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans ∑ x : ZMod q, ∑ y : ZMod q, ((g x : ℂ) * (g y : ℂ)) * ∑ r : ZMod q, eChar q ((x - y) * r)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
    · simp_rw [eChar_orthog]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : ∑ y : ZMod q, ((g x : ℂ) * (g y : ℂ)) * (if x - y = 0 then (q : ℂ) else 0) =
          (q : ℂ) * ((g x : ℂ) ^ 2) := by
        rw [Finset.sum_eq_single x]
        · simp [sq, mul_comm]
        · intro y _ hy
          have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
          simp [hne]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      exact hinner
  exact Complex.ofReal_injective hC

lemma u2_fourier_fourth (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    (q : ℝ) * (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)) =
      ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 := by
  have hC : (((q : ℝ) * (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)) : ℝ) : ℂ) =
      ((∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 : ℝ) : ℂ) := by
    symm
    push_cast
    have h4 : ∀ r : ZMod q,
        ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 4) =
          ∑ a : ZMod q, ∑ b : ZMod q, ∑ c : ZMod q, ∑ d : ZMod q,
            ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ)) *
              eChar q ((a - b + c - d) * r) := by
      intro r
      have hsq : ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) =
          ∑ a : ZMod q, ∑ b : ZMod q, ((g a : ℂ) * (g b : ℂ)) * eChar q ((a - b) * r) := by
        rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
        have harg : (a - b) * r = a * r + -(b * r) := by ring
        rw [harg, eChar_add]
        ring
      have hpow : ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 4) =
          ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) := by ring
      rw [hpow, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have harg : (a - b + c - d) * r = (a - b) * r + (c - d) * r := by ring
      rw [harg, eChar_add]
      ring
    simp_rw [h4]
    -- Push sum over r to innermost position
    trans ∑ a : ZMod q, ∑ b : ZMod q, ∑ c : ZMod q, ∑ d : ZMod q,
        ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ)) *
          ∑ r : ZMod q, eChar q ((a - b + c - d) * r)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
    · simp_rw [eChar_orthog]
      have hcollapse : ∀ a b c : ZMod q,
          ∑ d : ZMod q, ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ)) *
            (if a - b + c - d = 0 then (q : ℂ) else 0) =
          (q : ℂ) * ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (a - b + c) : ℂ)) := by
        intro a b c
        rw [Finset.sum_eq_single (a - b + c)]
        · simp [mul_comm, mul_left_comm, mul_assoc]
        · intro d _ hd
          have hne : a - b + c - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hcollapse, ← Finset.mul_sum]
      congr 1
      -- Reindex (a, b, c) -> (x, h₃, h₄) via a = x, b = x + h₃, c = x + h₃ + h₄ (so a - b + c = x + h₄)
      trans ∑ x : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
          (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₄) : ℂ) * (g (x + h₃ + h₄) : ℂ)
      · refine Finset.sum_congr rfl fun x _ => ?_
        calc ∑ b : ZMod q, ∑ c : ZMod q,
              (g x : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (x - b + c) : ℂ)
            = ∑ h₃ : ZMod q, ∑ c : ZMod q,
                (g x : ℂ) * (g (x + h₃) : ℂ) * (g c : ℂ) * (g (x - (x + h₃) + c) : ℂ) := by
              exact (Equiv.sum_comp (Equiv.addLeft x)
                (fun b => ∑ c : ZMod q, (g x : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (x - b + c) : ℂ))).symm
          _ = ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
                (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₄) : ℂ) * (g (x + h₃ + h₄) : ℂ) := by
              refine Finset.sum_congr rfl fun h₃ _ => ?_
              have hinner := (Equiv.sum_comp (Equiv.addLeft (x + h₃))
                (fun c => (g x : ℂ) * (g (x + h₃) : ℂ) * (g c : ℂ) * (g (x - (x + h₃) + c) : ℂ))).symm
              rw [hinner]
              refine Finset.sum_congr rfl fun h₄ _ => ?_
              have hsimp : x - (x + h₃) + (x + h₃ + h₄) = x + h₄ := by ring
              show (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₃ + h₄) : ℂ) * (g (x - (x + h₃) + (x + h₃ + h₄)) : ℂ) =
                (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₄) : ℂ) * (g (x + h₃ + h₄) : ℂ)
              rw [hsimp]
              ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₃ _ => ?_
        rw [Finset.sum_comm]
  exact Complex.ofReal_injective hC

lemma u2_parseval_extract (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r₀ : ZMod q,
      ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) ≤
        (q : ℝ) * ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2 := by
  have hne : (Finset.univ : Finset (ZMod q)).Nonempty := Finset.univ_nonempty
  obtain ⟨r₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q))
    (fun r => ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2) hne
  refine ⟨r₀, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsum2 : ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
    rw [parseval_zmod]
    have hgx : ∑ x : ZMod q, (g x) ^ 2 ≤ (q : ℝ) := by
      calc ∑ x : ZMod q, (g x) ^ 2
          ≤ ∑ _x : ZMod q, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 : |g x| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
            simpa [sq_abs] using h1
        _ = (q : ℝ) := by simp [ZMod.card]
    nlinarith
  have hsum4 : ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 ≤
      ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2 *
      ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hr := hmax r (Finset.mem_univ r)
    have hnn : 0 ≤ ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 := sq_nonneg _
    have hpow : ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 =
        ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 *
        ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hr hnn
  have h4le : (q : ℝ) * (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
      g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)) ≤
      (q : ℝ) * ((q : ℝ) * ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2) := by
    rw [u2_fourier_fourth]
    calc ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4
        ≤ ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2 *
          ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 := hsum4
      _ ≤ ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2 * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
      _ = (q : ℝ) * ((q : ℝ) * ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left h4le hqpos

lemma fourier_sq_le_sq_card (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) (r : ZMod q) :
    ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
  have h1 : ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ≤ (q : ℝ) := by
    calc ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖
        ≤ ∑ x : ZMod q, ‖(g x : ℂ) * eChar q (x * r)‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, eChar_norm, mul_one]
          exact hg x
      _ = (q : ℝ) := by simp [ZMod.card]
  nlinarith [norm_nonneg (∑ x : ZMod q, (g x : ℂ) * eChar q (x * r))]
/-- Gowers (1998) Cauchy-Schwarz additive-quadruple energy of the derivative spectrum `ξ`. -/
lemma u3_additive_energy (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (ξ : ZMod q → ZMod q) {η : ℝ}
    (hg : ∀ x, |g x| ≤ 1) (hη : 0 ≤ η)
    (hS : (q : ℝ) ^ 3 * η ≤
      ∑ h : ZMod q, ‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h)‖ ^ 2) :
    (q : ℝ) ^ 3 * η ^ 4 ≤
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  classical
  let S : ℝ := ∑ h : ZMod q, ‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h)‖ ^ 2
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Step 1: Rewrite S in terms of (x, u) and inner sum over h
  have hS_eq : (S : ℂ) = ∑ x : ZMod q, ∑ u : ZMod q,
      ((g x * g (x + u) : ℝ) : ℂ) *
        (∑ h : ZMod q, ((g (x + h) * g (x + u + h) : ℝ) : ℂ) * eChar q (-(u * ξ h))) := by
    unfold S
    simp only [Complex.ofReal_sum, Complex.ofReal_pow]
    have hterm : ∀ h : ZMod q,
        ((‖∑ x : ZMod q, ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h)‖ : ℂ) ^ 2) =
          ∑ x : ZMod q, ∑ u : ZMod q,
            ((g x * g (x + u) : ℝ) : ℂ) *
              (((g (x + h) * g (x + u + h) : ℝ) : ℂ) * eChar q (-(u * ξ h))) := by
      intro h
      rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      calc ∑ y : ZMod q,
            ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h) *
              star (((g y * g (y + h) : ℝ) : ℂ) * eChar q (y * ξ h))
          = ∑ u : ZMod q,
            ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h) *
              star (((g (x + u) * g (x + u + h) : ℝ) : ℂ) * eChar q ((x + u) * ξ h)) := by
            exact (Equiv.sum_comp (Equiv.addLeft x)
              (fun y => ((g x * g (x + h) : ℝ) : ℂ) * eChar q (x * ξ h) *
                star (((g y * g (y + h) : ℝ) : ℂ) * eChar q (y * ξ h)))).symm
        _ = ∑ u : ZMod q,
            ((g x * g (x + u) : ℝ) : ℂ) *
              (((g (x + h) * g (x + u + h) : ℝ) : ℂ) * eChar q (-(u * ξ h))) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
            have harg : -(u * ξ h) = x * ξ h + -((x + u) * ξ h) := by ring
            rw [harg, eChar_add]
            push_cast
            ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum]
  -- Step 2: Cauchy-Schwarz #1 over (x, u)
  let A (x u : ZMod q) : ℂ :=
    ∑ h : ZMod q, ((g (x + h) * g (x + u + h) : ℝ) : ℂ) * eChar q (-(u * ξ h))
  have hS_norm : S ≤ ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ := by
    have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hSnn]
    rw [h1, hS_eq]
    calc ‖∑ x : ZMod q, ∑ u : ZMod q, ((g x * g (x + u) : ℝ) : ℂ) * A x u‖
        ≤ ∑ x : ZMod q, ‖∑ u : ZMod q, ((g x * g (x + u) : ℝ) : ℂ) * A x u‖ := norm_sum_le _ _
      _ ≤ ∑ x : ZMod q, ∑ u : ZMod q, ‖((g x * g (x + u) : ℝ) : ℂ) * A x u‖ :=
          Finset.sum_le_sum fun x _ => norm_sum_le _ _
      _ ≤ ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hle1 : |g x| * |g (x + u)| ≤ 1 := by
            calc |g x| * |g (x + u)| ≤ 1 * 1 := mul_le_mul (hg x) (hg (x + u)) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |g x| * |g (x + u)| * ‖A x u‖ ≤ 1 * ‖A x u‖ :=
                mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
            _ = ‖A x u‖ := one_mul _
  have hCS1 : S ^ 2 ≤ (q : ℝ) ^ 2 * ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 := by
    have hprod : ∑ p : ZMod q × ZMod q, ‖A p.1 p.2‖ = ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ :=
      Fintype.sum_prod_type _
    have hprod2 : ∑ p : ZMod q × ZMod q, ‖A p.1 p.2‖ ^ 2 = ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 :=
      Fintype.sum_prod_type _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q × ZMod q))
      (fun _ => (1 : ℝ)) (fun p => ‖A p.1 p.2‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul, mul_one] at hcs
    rw [Nat.cast_mul, ← sq] at hcs
    rw [hprod, hprod2] at hcs
    calc S ^ 2 ≤ (∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖) ^ 2 :=
          pow_le_pow_left₀ hSnn hS_norm 2
      _ ≤ (q : ℝ) ^ 2 * ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 := hcs
  -- Step 3: Exact identity for ∑ x u, ‖A x u‖^2 = ∑ h₁ t, ‖∑ z, g z * g (z + t) * eChar q (z * (ξ h₁ - ξ (h₁ + t)))‖^2
  have hA2 : ∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 =
      ∑ h₁ : ZMod q, ∑ t : ZMod q,
        ‖∑ z : ZMod q, ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * (ξ h₁ - ξ (h₁ + t)))‖ ^ 2 := by
    have hC : ((∑ x : ZMod q, ∑ u : ZMod q, ‖A x u‖ ^ 2 : ℝ) : ℂ) =
        ((∑ h₁ : ZMod q, ∑ t : ZMod q,
          ‖∑ z : ZMod q, ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * (ξ h₁ - ξ (h₁ + t)))‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      have hL : ∀ x u : ZMod q, ((‖A x u‖ : ℂ) ^ 2) =
          ∑ h₁ : ZMod q, ∑ t : ZMod q,
            ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
            ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
            eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
        intro x u
        rw [ofReal_norm_sq]
        dsimp only [A]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum]
        calc ∑ h₂ : ZMod q,
              ((g (x + h₁) * g (x + u + h₁) : ℝ) : ℂ) * eChar q (-(u * ξ h₁)) *
                star (((g (x + h₂) * g (x + u + h₂) : ℝ) : ℂ) * eChar q (-(u * ξ h₂)))
            = ∑ t : ZMod q,
              ((g (x + h₁) * g (x + u + h₁) : ℝ) : ℂ) * eChar q (-(u * ξ h₁)) *
                star (((g (x + (h₁ + t)) * g (x + u + (h₁ + t)) : ℝ) : ℂ) * eChar q (-(u * ξ (h₁ + t)))) := by
              exact (Equiv.sum_comp (Equiv.addLeft h₁)
                (fun h₂ => ((g (x + h₁) * g (x + u + h₁) : ℝ) : ℂ) * eChar q (-(u * ξ h₁)) *
                  star (((g (x + h₂) * g (x + u + h₂) : ℝ) : ℂ) * eChar q (-(u * ξ h₂))))).symm
          _ = ∑ t : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
              have harg : -(u * (ξ h₁ - ξ (h₁ + t))) = -(u * ξ h₁) + -(-(u * ξ (h₁ + t))) := by ring
              rw [harg, eChar_add]
              have ha1 : x + (h₁ + t) = x + h₁ + t := by ring
              have ha2 : x + u + (h₁ + t) = x + u + h₁ + t := by ring
              rw [ha1, ha2]
              push_cast
              ring
      simp_rw [hL]
      -- Swap (x, u) inside (h₁, t)
      trans ∑ h₁ : ZMod q, ∑ t : ZMod q, ∑ x : ZMod q, ∑ u : ZMod q,
          ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
          ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
          eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
      · rw [Finset.sum_comm]
        calc ∑ u : ZMod q, ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ t : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
            = ∑ u : ZMod q, ∑ h₁ : ZMod q, ∑ t : ZMod q, ∑ x : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h₁ _ => ?_
              rw [Finset.sum_comm]
          _ = ∑ h₁ : ZMod q, ∑ t : ZMod q, ∑ x : ZMod q, ∑ u : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun t _ => ?_
        -- Reindex x -> z = x + h₁, then u -> w = z + u
        rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
        calc ∑ x : ZMod q, ∑ u : ZMod q,
              ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) *
              ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
            = ∑ z : ZMod q, ∑ u : ZMod q,
              ((g z * g (z + t) : ℝ) : ℂ) *
              ((g (z + u) * g (z + u + t) : ℝ) : ℂ) *
              eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) := by
              have hcomp := Equiv.sum_comp (Equiv.addRight h₁)
                (fun z => ∑ u : ZMod q,
                  ((g z * g (z + t) : ℝ) : ℂ) *
                  ((g (z + u) * g (z + u + t) : ℝ) : ℂ) *
                  eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))))
              rw [← hcomp]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
              have h1 : x + h₁ + u = x + u + h₁ := by ring
              show ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) * ((g (x + u + h₁) * g (x + u + h₁ + t) : ℝ) : ℂ) *
                  eChar q (-(u * (ξ h₁ - ξ (h₁ + t)))) =
                ((g (x + h₁) * g (x + h₁ + t) : ℝ) : ℂ) * ((g (x + h₁ + u) * g (x + h₁ + u + t) : ℝ) : ℂ) *
                  eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
              rw [h1]
          _ = ∑ z : ZMod q,
              ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * (ξ h₁ - ξ (h₁ + t))) *
                ∑ w : ZMod q, star (((g w * g (w + t) : ℝ) : ℂ) * eChar q (w * (ξ h₁ - ξ (h₁ + t)))) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              calc ∑ u : ZMod q,
                    ((g z * g (z + t) : ℝ) : ℂ) *
                    ((g (z + u) * g (z + u + t) : ℝ) : ℂ) *
                    eChar q (-(u * (ξ h₁ - ξ (h₁ + t))))
                  = ∑ w : ZMod q,
                    ((g z * g (z + t) : ℝ) : ℂ) *
                    ((g w * g (w + t) : ℝ) : ℂ) *
                    eChar q (-((w - z) * (ξ h₁ - ξ (h₁ + t)))) := by
                    have hcomp := (Equiv.sum_comp (Equiv.addLeft z)
                      (fun w => ((g z * g (z + t) : ℝ) : ℂ) *
                        ((g w * g (w + t) : ℝ) : ℂ) *
                        eChar q (-((w - z) * (ξ h₁ - ξ (h₁ + t)))))).symm
                    rw [hcomp]
                    refine Finset.sum_congr rfl fun u _ => ?_
                    simp
                _ = ∑ w : ZMod q,
                    ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * (ξ h₁ - ξ (h₁ + t))) *
                      star (((g w * g (w + t) : ℝ) : ℂ) * eChar q (w * (ξ h₁ - ξ (h₁ + t)))) := by
                    refine Finset.sum_congr rfl fun w _ => ?_
                    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
                    have harg : -((w - z) * (ξ h₁ - ξ (h₁ + t))) =
                        z * (ξ h₁ - ξ (h₁ + t)) + -(w * (ξ h₁ - ξ (h₁ + t))) := by ring
                    rw [harg, eChar_add]
                    ring
    exact Complex.ofReal_injective hC
  -- Step 4: Group by (t, s) with N(t, s) = #{h₁ : ξ h₁ - ξ (h₁ + t) = s}
  let N (t s : ZMod q) : ℕ :=
    ((Finset.univ : Finset (ZMod q)).filter (fun h₁ => ξ h₁ - ξ (h₁ + t) = s)).card
  let G (t s : ZMod q) : ℝ :=
    ‖∑ z : ZMod q, ((g z * g (z + t) : ℝ) : ℂ) * eChar q (z * s)‖ ^ 2
  have hgroup : ∑ h₁ : ZMod q, ∑ t : ZMod q, G t (ξ h₁ - ξ (h₁ + t)) =
      ∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    calc ∑ h₁ : ZMod q, G t (ξ h₁ - ξ (h₁ + t))
        = ∑ s : ZMod q, ∑ h₁ ∈ (Finset.univ : Finset (ZMod q)).filter (fun h₁ => ξ h₁ - ξ (h₁ + t) = s),
            G t (ξ h₁ - ξ (h₁ + t)) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = ∑ s : ZMod q, (N t s : ℝ) * G t s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          calc ∑ h₁ ∈ (Finset.univ : Finset (ZMod q)).filter (fun h₁ => ξ h₁ - ξ (h₁ + t) = s),
                G t (ξ h₁ - ξ (h₁ + t))
              = ∑ _h₁ ∈ (Finset.univ : Finset (ZMod q)).filter (fun h₁ => ξ h₁ - ξ (h₁ + t) = s),
                G t s := by
                refine Finset.sum_congr rfl fun h₁ hh => ?_
                rw [(Finset.mem_filter.mp hh).2]
            _ = (N t s : ℝ) * G t s := by simp [N]
  -- Step 5: Cauchy-Schwarz #2 over (t, s)
  have hCS2 : (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 ≤
      (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) ^ 2) *
      (∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q × ZMod q))
      (fun p => (N p.1 p.2 : ℝ)) (fun p => G p.1 p.2)
    simpa only [Fintype.sum_prod_type] using hcs
  -- Step 6: ∑ t s, (G t s)^2 ≤ q^5
  have hG4 : ∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2 ≤ (q : ℝ) ^ 5 := by
    calc ∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2
        ≤ ∑ _t : ZMod q, (q : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hgt : ∀ z, |g z * g (z + t)| ≤ 1 := fun z => by
            rw [abs_mul]
            calc |g z| * |g (z + t)| ≤ 1 * 1 := mul_le_mul (hg z) (hg (z + t)) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hGmax : ∀ s, G t s ≤ (q : ℝ) ^ 2 := fun s => fourier_sq_le_sq_card q (fun z => g z * g (z + t)) hgt s
          have hGsum : ∑ s : ZMod q, G t s ≤ (q : ℝ) ^ 2 := by
            dsimp only [G]
            rw [parseval_zmod]
            have h1 : ∑ z : ZMod q, (g z * g (z + t)) ^ 2 ≤ (q : ℝ) := by
              calc ∑ z : ZMod q, (g z * g (z + t)) ^ 2
                  ≤ ∑ _z : ZMod q, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun z _ => ?_
                    have h : |g z * g (z + t)| ^ 2 ≤ (1 : ℝ) ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) (hgt z) 2
                    simpa [sq_abs] using h
                _ = (q : ℝ) := by simp [ZMod.card]
            nlinarith
          calc ∑ s : ZMod q, (G t s) ^ 2
              ≤ ∑ s : ZMod q, (q : ℝ) ^ 2 * G t s := by
                refine Finset.sum_le_sum fun s _ => ?_
                have hnn : 0 ≤ G t s := sq_nonneg _
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hGmax s) hnn
            _ = (q : ℝ) ^ 2 * ∑ s : ZMod q, G t s := by rw [← Finset.mul_sum]
            _ ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hGsum (sq_nonneg _)
            _ = (q : ℝ) ^ 4 := by ring
      _ = (q : ℝ) ^ 5 := by simp [ZMod.card]; ring
  -- Step 7: ∑ t s, (N t s)^2 = E(ξ)
  let E : ℕ := ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card
  have hN2_eq : ∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) ^ 2 = (E : ℝ) := by
    suffices hNat : ∑ t : ZMod q, ∑ s : ZMod q, (N t s) ^ 2 = E by
      exact_mod_cast hNat
    -- Bijection between {(t, h₁, h₂) : ξ h₁ - ξ (h₁ + t) = ξ h₂ - ξ (h₂ + t)} and E
    let Tset : Finset (ZMod q × ZMod q × ZMod q) :=
      Finset.univ.filter (fun p => ξ p.2.1 - ξ (p.2.1 + p.1) = ξ p.2.2 - ξ (p.2.2 + p.1))
    have hLHS : ∑ t : ZMod q, ∑ s : ZMod q, (N t s) ^ 2 = Tset.card := by
      have h1 : ∀ t : ZMod q, ∑ s : ZMod q, (N t s) ^ 2 =
          ((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = ξ p.2 - ξ (p.2 + t))).card := by
        intro t
        have hfib : ((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = ξ p.2 - ξ (p.2 + t))).card =
          ∑ s : ZMod q, (((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = ξ p.2 - ξ (p.2 + t))).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = s)).card := by
          exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun s _ => ?_
        let Fts := (Finset.univ : Finset (ZMod q)).filter (fun h => ξ h - ξ (h + t) = s)
        have hprod : (((Finset.univ : Finset (ZMod q × ZMod q)).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = ξ p.2 - ξ (p.2 + t))).filter
            (fun p => ξ p.1 - ξ (p.1 + t) = s)) = Fts ×ˢ Fts := by
          ext ⟨h₁, h₂⟩
          simp only [Fts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
          constructor
          · rintro ⟨heq, hs⟩
            exact ⟨hs, heq.symm.trans hs⟩
          · rintro ⟨h1s, h2s⟩
            exact ⟨h1s.trans h2s.symm, h1s⟩
        rw [hprod, Finset.card_product, sq]
      simp_rw [h1]
      have hfib2 : Tset.card = ∑ t : ZMod q, (Tset.filter (fun p => p.1 = t)).card := by
        exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      rw [hfib2]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.card_bij (fun p _ => (t, p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp, trivial⟩
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2.1 heq.2.2
      · intro p hp
        simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨t', h₁, h₂⟩
        dsimp only at hp
        obtain ⟨hp1, rfl⟩ := hp
        refine ⟨(h₁, h₂), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp1
    rw [hLHS]
    -- Bijection Tset ≃ E via (t, h₁, h₂) ↦ (h₁, h₂ + t, h₂, h₁ + t)
    refine Finset.card_bij (fun p _ => (p.2.1, p.2.2 + p.1, p.2.2, p.2.1 + p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨by ring, ?_⟩
      linear_combination hp
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases p₁ with ⟨t₁, a₁, c₁⟩
      rcases p₂ with ⟨t₂, a₂, c₂⟩
      dsimp only at heq
      obtain ⟨rfl, _, rfl, ht⟩ := heq
      have ht' : t₁ = t₂ := add_left_cancel ht
      subst ht'
      rfl
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases r with ⟨a, b, c, d⟩
      dsimp only at hr
      refine ⟨(d - a, a, c), ?_, ?_⟩
      · simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcb : c + (d - a) = b := by linear_combination -hr.1
        have had : a + (d - a) = d := by ring
        rw [had, hcb]
        linear_combination hr.2
      · exact Prod.ext rfl (Prod.ext (by linear_combination -hr.1) (Prod.ext rfl (by ring)))
  -- Step 8: Combine!
  have hS4 : S ^ 4 ≤ (q : ℝ) ^ 9 * (E : ℝ) := by
    have h1 : S ^ 2 ≤ (q : ℝ) ^ 2 * ∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s := by
      rw [← hgroup, ← hA2]
      exact hCS1
    have h1sq : S ^ 4 ≤ (q : ℝ) ^ 4 * (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 := by
      have h := pow_le_pow_left₀ (sq_nonneg S) h1 2
      have hpow4 : (S ^ 2) ^ 2 = S ^ 4 := by ring
      have hrhs : ((q : ℝ) ^ 2 * ∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 =
          (q : ℝ) ^ 4 * (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 := by ring
      rw [hpow4, hrhs] at h
      exact h
    calc S ^ 4
        ≤ (q : ℝ) ^ 4 * (∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) * G t s) ^ 2 := h1sq
      _ ≤ (q : ℝ) ^ 4 * ((∑ t : ZMod q, ∑ s : ZMod q, (N t s : ℝ) ^ 2) *
          (∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS2 (by positivity)
      _ = (q : ℝ) ^ 4 * ((E : ℝ) * (∑ t : ZMod q, ∑ s : ZMod q, (G t s) ^ 2)) := by
          rw [hN2_eq]
      _ ≤ (q : ℝ) ^ 4 * ((E : ℝ) * (q : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG4 (Nat.cast_nonneg E)) (by positivity)
      _ = (q : ℝ) ^ 9 * (E : ℝ) := by ring
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hlow : ((q : ℝ) ^ 3 * η) ^ 4 ≤ S ^ 4 :=
    pow_le_pow_left₀ (by positivity) hS 4
  have hmul : (q : ℝ) ^ 9 * ((q : ℝ) ^ 3 * η ^ 4) ≤ (q : ℝ) ^ 9 * (E : ℝ) := by
    calc (q : ℝ) ^ 9 * ((q : ℝ) ^ 3 * η ^ 4) = ((q : ℝ) ^ 3 * η) ^ 4 := by ring
      _ ≤ S ^ 4 := hlow
      _ ≤ (q : ℝ) ^ 9 * (E : ℝ) := hS4
  exact le_of_mul_le_mul_left hmul (pow_pos hqpos 9)

lemma u4_parseval_extract (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod q → ZMod q → ZMod q,
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          eChar q (x * ξ h₁ h₂)‖ ^ 2 := by
  have hex : ∀ h₁ h₂ : ZMod q, ∃ r₀ : ZMod q,
      ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (q : ℝ) * ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        eChar q (x * r₀)‖ ^ 2 := by
    intro h₁ h₂
    let g : ZMod q → ℝ := fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)
    have hg : ∀ x, |g x| ≤ 1 := fun x => by
      dsimp only [g]
      have h1 : |f x| ≤ 1 := hf x
      have h2 : |f (x + h₁)| ≤ 1 := hf (x + h₁)
      have h3 : |f (x + h₂)| ≤ 1 := hf (x + h₂)
      have h4 : |f (x + h₁ + h₂)| ≤ 1 := hf (x + h₁ + h₂)
      simp only [abs_mul]
      have ha : |f x| * |f (x + h₁)| ≤ 1 := by
        calc |f x| * |f (x + h₁)| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hb : |f x| * |f (x + h₁)| * |f (x + h₂)| ≤ 1 := by
        calc |f x| * |f (x + h₁)| * |f (x + h₂)| ≤ 1 * 1 := mul_le_mul ha h3 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc |f x| * |f (x + h₁)| * |f (x + h₂)| * |f (x + h₁ + h₂)| ≤ 1 * 1 :=
            mul_le_mul hb h4 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨r₀, hr₀⟩ := u2_parseval_extract q g hg
    refine ⟨r₀, ?_⟩
    have hEq : (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) =
      ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q, g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := by
      refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      have s9 : x + h₃ + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₃ + h₄ := by ring
      have s6 : x + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₄ := by ring
      have s3 : x + h₃ + h₁ + h₂ = x + h₁ + h₂ + h₃ := by ring
      have s8 : x + h₃ + h₄ + h₂ = x + h₂ + h₃ + h₄ := by ring
      have s7 : x + h₃ + h₄ + h₁ = x + h₁ + h₃ + h₄ := by ring
      have s5 : x + h₄ + h₂ = x + h₂ + h₄ := by ring
      have s4 : x + h₄ + h₁ = x + h₁ + h₄ := by ring
      have s2 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
      have s1 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
      rw [s9, s8, s7, s6, s5, s4, s3, s2, s1]
      ring
    rw [hEq]
    exact hr₀
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h₂ _ => hξ h₁ h₂

lemma u4_additive_energy (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q → ZMod q) {η : ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hη : 0 ≤ η)
    (hS : (q : ℝ) ^ 4 * η ≤
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          eChar q (x * ξ h₁ h₂)‖ ^ 2) :
    (q : ℝ) ^ 4 * η ^ 4 ≤
      ∑ h₁ : ZMod q,
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let S (h₁ : ZMod q) : ℝ :=
    ∑ h₂ : ZMod q, ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
      eChar q (x * ξ h₁ h₂)‖ ^ 2
  let E (h₁ : ZMod q) : ℝ :=
    ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)
  have hfiber : ∀ h₁ : ZMod q, (S h₁) ^ 4 ≤ (q : ℝ) ^ 9 * E h₁ := by
    intro h₁
    let g : ZMod q → ℝ := fun x => f x * f (x + h₁)
    have hg : ∀ x, |g x| ≤ 1 := fun x => by
      dsimp only [g]
      rw [abs_mul]
      calc |f x| * |f (x + h₁)| ≤ 1 * 1 := mul_le_mul (hf x) (hf (x + h₁)) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hSeq : S h₁ = ∑ h₂ : ZMod q, ‖∑ x : ZMod q, ((g x * g (x + h₂) : ℝ) : ℂ) * eChar q (x * ξ h₁ h₂)‖ ^ 2 := by
      dsimp only [S, g]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun x _ => ?_
      have hs : x + h₂ + h₁ = x + h₁ + h₂ := by ring
      rw [hs]
      congr 1
      push_cast
      ring
    have hSn : 0 ≤ S h₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let η₁ : ℝ := S h₁ / (q : ℝ) ^ 3
    have hη₁ : 0 ≤ η₁ := div_nonneg hSn (by positivity)
    have hbound : (q : ℝ) ^ 3 * η₁ ≤
        ∑ h₂ : ZMod q, ‖∑ x : ZMod q, ((g x * g (x + h₂) : ℝ) : ℂ) * eChar q (x * ξ h₁ h₂)‖ ^ 2 := by
      rw [← hSeq]
      dsimp only [η₁]
      field_simp [hqpos.ne']
      exact le_rfl
    have hE := u3_additive_energy q g (ξ h₁) hg hη₁ hbound
    have hcalc : (S h₁) ^ 4 = (q : ℝ) ^ 9 * ((q : ℝ) ^ 3 * η₁ ^ 4) := by
      dsimp only [η₁]
      field_simp [hqpos.ne']
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hCS_a : (∑ h₁ : ZMod q, S h₁) ^ 2 ≤ (q : ℝ) * ∑ h₁ : ZMod q, (S h₁) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q)) (fun _ => (1 : ℝ)) S
    simpa [ZMod.card] using hcs
  have hCS_b : (∑ h₁ : ZMod q, (S h₁) ^ 2) ^ 2 ≤ (q : ℝ) * ∑ h₁ : ZMod q, ((S h₁) ^ 2) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q)) (fun _ => (1 : ℝ)) (fun h₁ => (S h₁) ^ 2)
    simpa [ZMod.card] using hcs
  have hsum_nn : 0 ≤ ∑ h₁ : ZMod q, S h₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow4 : (∑ h₁ : ZMod q, S h₁) ^ 4 ≤ (q : ℝ) ^ 3 * ∑ h₁ : ZMod q, (S h₁) ^ 4 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg _) hCS_a 2
    have hL : ((∑ h₁ : ZMod q, S h₁) ^ 2) ^ 2 = (∑ h₁ : ZMod q, S h₁) ^ 4 := by ring
    have hR : ((q : ℝ) * ∑ h₁ : ZMod q, (S h₁) ^ 2) ^ 2 = (q : ℝ) ^ 2 * (∑ h₁ : ZMod q, (S h₁) ^ 2) ^ 2 := by ring
    rw [hL, hR] at h1
    calc (∑ h₁ : ZMod q, S h₁) ^ 4
        ≤ (q : ℝ) ^ 2 * (∑ h₁ : ZMod q, (S h₁) ^ 2) ^ 2 := h1
      _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) * ∑ h₁ : ZMod q, ((S h₁) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hCS_b (sq_nonneg _)
      _ = (q : ℝ) ^ 3 * ∑ h₁ : ZMod q, (S h₁) ^ 4 := by
          have hs : ∀ h₁ : ZMod q, ((S h₁) ^ 2) ^ 2 = (S h₁) ^ 4 := fun _ => by ring
          simp_rw [hs]
          ring
  have hfinal : (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * η ^ 4) ≤ (q : ℝ) ^ 12 * ∑ h₁ : ZMod q, E h₁ := by
    calc (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * η ^ 4) = ((q : ℝ) ^ 4 * η) ^ 4 := by ring
      _ ≤ (∑ h₁ : ZMod q, S h₁) ^ 4 := pow_le_pow_left₀ (by positivity) hS 4
      _ ≤ (q : ℝ) ^ 3 * ∑ h₁ : ZMod q, (S h₁) ^ 4 := hpow4
      _ ≤ (q : ℝ) ^ 3 * ∑ h₁ : ZMod q, (q : ℝ) ^ 9 * E h₁ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ => hfiber h₁) (by positivity)
      _ = (q : ℝ) ^ 12 * ∑ h₁ : ZMod q, E h₁ := by rw [← Finset.mul_sum]; ring
  exact le_of_mul_le_mul_left hfinal (pow_pos hqpos 12)

lemma u3_parseval_extract (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∃ ξ : ZMod q → ZMod q,
      ∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (q : ℝ) * ∑ h₁ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) : ℝ) : ℂ) * eChar q (x * ξ h₁)‖ ^ 2 := by
  have hex : ∀ h₁ : ZMod q, ∃ r₀ : ZMod q,
      ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (q : ℝ) * ‖∑ x : ZMod q, ((f x * f (x + h₁) : ℝ) : ℂ) * eChar q (x * r₀)‖ ^ 2 := by
    intro h₁
    let g : ZMod q → ℝ := fun x => f x * f (x + h₁)
    have hg : ∀ x, |g x| ≤ 1 := fun x => by
      dsimp only [g]
      rw [abs_mul]
      calc |f x| * |f (x + h₁)| ≤ 1 * 1 := mul_le_mul (hf x) (hf (x + h₁)) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨r₀, hr₀⟩ := u2_parseval_extract q g hg
    refine ⟨r₀, ?_⟩
    have hEq : (∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) =
      ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q, g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) := by
      refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      have s3 : x + h₂ + h₃ + h₁ = x + h₁ + h₂ + h₃ := by ring
      have s2 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
      have s1 : x + h₂ + h₁ = x + h₁ + h₂ := by ring
      rw [s3, s2, s1]
      ring
    rw [hEq]
    exact hr₀
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  have hreord : (∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) =
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ x : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_comm]
  rw [hreord, Finset.mul_sum]
  exact Finset.sum_le_sum fun h₁ _ => hξ h₁

end GowersEngine


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R2.H2 := by
  intro q hqPrime hq5 E hfree α f hth
  have : NeZero q := ⟨hqPrime.out.ne_zero⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqPrime.out.pos
  have hf : ∀ x : ZMod q, |f x| ≤ 1 := fun x => by
    have hcard : (E.card : ℝ) ≤ (q : ℝ) := by
      have hle : E.card ≤ Fintype.card (ZMod q) := Finset.card_le_univ E
      rw [ZMod.card] at hle; exact_mod_cast hle
    have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqpos.le
    have hα1 : α ≤ 1 := (div_le_one hqpos).mpr hcard
    dsimp only [f]
    by_cases hx : x ∈ E
    · simp only [hx, ite_true]; rw [abs_le]; constructor <;> linarith
    · simp only [hx, ite_false, zero_sub, abs_neg, abs_of_nonneg hα0]; exact hα1
  have hu3 := GenVN.u3_gen_von_neumann_4ap_free q hq5 E hfree hth
  obtain ⟨ξ, hξ⟩ := GowersEngine.u3_parseval_extract q f hf
  refine ⟨ξ, ?_⟩
  have hmul : (q : ℝ) * ((q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ≤ (q : ℝ) * ∑ h : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) * GowersEngine.eChar q (x * ξ h)‖ ^ 2 := by
    calc (q : ℝ) * ((q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) = (q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
      _ ≤ _ := hu3
      _ ≤ _ := hξ
  exact le_of_mul_le_mul_left hmul hqpos
