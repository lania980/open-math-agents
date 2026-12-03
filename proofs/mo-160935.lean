import OMAStatements.S_mo_160935
import Mathlib
open CategoryTheory OMA.S_mo_160935

theorem OMA.solution : type_of% @OMA.S_mo_160935.main := by
  intro X _ A B f
  constructor
  · intro hc
    let F : A ⟶ B := { f := f, comm' := by
                          intro i j hij
                          have he : i + 1 = j := hij
                          subst j
                          exact hc i }
    refine ⟨F, fun _ => rfl, fun n => ?_⟩
    exact ⟨{ toFun := fun a => a ≫ (DerivedCategory.Q.map F)⟦n⟧',
             map_zero' := by simp, map_add' := by intros; simp }, fun _ => rfl⟩
  · rintro ⟨F, hf, _⟩ i
    simpa only [hf] using F.comm i (i+1)
