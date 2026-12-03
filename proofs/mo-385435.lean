import OMAStatements.S_mo_385435
import Mathlib

open OMA.S_mo_385435
private def h (x : Phase) := x.2 ^ 2
private def g (x : Phase) := 2 - x.2 ^ 2
private lemma ham_h (x : Phase) : ham h x = (2*x.2,0) := by
  unfold ham h
  simp [deriv_pow]
private lemma ham_g (x : Phase) : ham g x = (-(2*x.2),0) := by
  have D := (hasDerivAt_const x.2 (2 : ℝ)).sub ((hasDerivAt_id x.2).pow 2)
  unfold ham g
  simp [show deriv (fun p : ℝ => 2 - p^2) x.2 = -(2*x.2) by simpa using D.deriv]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385435.main) := by
  intro claim
  let F := fun (t : ℝ) (x : Phase) => (x.1 + t*(2*x.2),x.2)
  let K := fun (t : ℝ) (x : Phase) => (x.1 + t*(-(2*x.2)),x.2)
  have dh : Defines h (fun _ => -1) (fun _ => 1) := by
    refine ⟨by unfold h; fun_prop, ?_, ?_⟩
    · intro x; simp [h, sq_eq_one_iff, or_comm]
    · intro x hx hz
      have hz' := congrArg Prod.fst hz
      rw [ham_h] at hz'
      change 2*x.2 = 0 at hz'
      change x.2^2 = 1 at hx
      nlinarith
  have dg : Defines g (fun _ => -1) (fun _ => 1) := by
    refine ⟨by unfold g; fun_prop, ?_, ?_⟩
    · intro x
      change 2-x.2^2 = 1 ↔ _
      rw [show 2-x.2^2 = 1 ↔ x.2^2 = 1 by constructor <;> intro e <;> linarith, sq_eq_one_iff, or_comm]
    · intro x hx hz
      have hz' := congrArg Prod.fst hz
      rw [ham_g] at hz'
      change -(2*x.2) = 0 at hz'
      change 2-x.2^2 = 1 at hx
      nlinarith
  have fh : FlowOf h F := by
    refine ⟨by intro x; simp [F], ?_⟩
    intro t x
    rw [ham_h]
    simpa [F] using (((hasDerivAt_const t x.1).add ((hasDerivAt_id t).mul_const (2*x.2))).prodMk (hasDerivAt_const t x.2))
  have fg : FlowOf g K := by
    refine ⟨by intro x; simp [K], ?_⟩
    intro t x
    rw [ham_g]
    simpa [K] using (((hasDerivAt_const t x.1).add ((hasDerivAt_id t).mul_const (-(2*x.2)))).prodMk (hasDerivAt_const t x.2))
  obtain ⟨σ, hs⟩ := claim _ _ contDiff_const contDiff_const (by intro q; norm_num) h g F K dh dg fh fg
  obtain ⟨pos,eq⟩ := (hs (fun _ => 1) (by simp)).2 1 0
  have hp := pos one_pos
  have he := congrArg Prod.fst eq
  change 0 + 1 * (-(2*1)) = 0 + σ 1 (0,1) * (2*1) at he
  linarith
