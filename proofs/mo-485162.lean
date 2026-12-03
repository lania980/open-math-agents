import OMAStatements.S_mo_485162

open OMA.S_mo_485162

theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  have hB (n : ℕ) : B (n + 1) = 2 * (2 * (n : ℚ) + 1) * B n / (n + 1) := by
    apply (eq_div_iff (by positivity : (n : ℚ) + 1 ≠ 0)).2
    rw [mul_comm (B (n + 1))]
    unfold B
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  constructor <;> intros <;> simp only [hB] <;> push_cast <;> field_simp <;> ring
