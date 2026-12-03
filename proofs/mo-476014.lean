import OMAStatements.S_mo_476014
open Real
/-!
Retains @Solfanbtc's counterexample from PR #26602 and uses the square-root
inequality method in @etaubman's earlier companion to statement PR #21258,
commit ebbf5ffd2085a61270d18e1a587164ed121ba7f8. The same positive functions,
half-convexity, sandwich bounds and nonconvexity witness are preserved.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476014.main) := by
  intro h
  let f : ℝ → ℝ := fun x => 1 + x + sqrt x
  let g : ℝ → ℝ := fun x => 1 + x
  have hconv : ConvexOn ℝ (Set.Ioi 0) f := by
    apply h (1 / 2) f g 1 2 (by norm_num) (by norm_num)
    · exact fun x hx => by dsimp [f]; positivity
    · intro x hx y hy u hu0 hu1
      dsimp [f]
      rw [← sqrt_eq_rpow u, ← sqrt_eq_rpow (1 - u)]
      have := le_sqrt_self_iff.mpr hu1.le
      have : 1 - u ≤ sqrt (1 - u) := le_sqrt_self_iff.mpr (by linarith)
      have hsqrt_add :
          sqrt (u * x + (1 - u) * y) ≤
            sqrt u * sqrt x + sqrt (1 - u) * sqrt y := by
        rw [← sqrt_mul hu0.le, ← sqrt_mul (sub_nonneg.mpr hu1.le)]
        apply sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        nlinarith [sq_sqrt (mul_nonneg hu0.le hx.le),
          sq_sqrt (mul_nonneg (sub_nonneg.mpr hu1.le) hy.le),
          mul_nonneg (sqrt_nonneg (u * x)) (sqrt_nonneg ((1 - u) * y))]
      nlinarith
    · exact fun x hx => by dsimp [g]; linarith
    · refine ⟨convex_Ioi 0, ?_⟩
      intro x hx y hy a b ha hb hab
      change 1 + (a * x + b * y) ≤ a * (1 + x) + b * (1 + y)
      nlinarith
    · norm_num
    · norm_num
    · intro x hx
      dsimp [f, g]
      constructor <;> nlinarith [sqrt_nonneg x, sq_sqrt hx.le]
  have hineq := hconv.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (9 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  change 1 + ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 9) +
      sqrt ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 9) ≤
    (1 / 2 : ℝ) * (1 + 1 + sqrt 1) + (1 / 2 : ℝ) * (1 + 9 + sqrt 9) at hineq
  norm_num [show sqrt 9 = 3 by rw [show (9:ℝ) = 3 ^ 2 by norm_num]; simp] at hineq
  have hs5 : 2 < sqrt 5 := lt_sqrt_of_sq_lt (by norm_num)
  linarith
