import OMAStatements.S_mo_361098

/-!
A morphism of monads `σ : T₁ ⟶ T₂` is natural and compatible with the units. For a thunkable
`f : X ⟶ T₁ Y`:
`f ≫ σ ≫ T₂ η₂ = f ≫ σ ≫ T₂ η₁ ≫ T₂ σ = f ≫ T₁ η₁ ≫ σ ≫ T₂ σ = η₁ ≫ T₁ f ≫ σ ≫ T₂ σ
  = η₁ ≫ σ ≫ T₂ f ≫ T₂ σ = η₂ ≫ T₂ (f ≫ σ)`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_361098.main := by
  rintro ⟨C, _, T₁, T₂, σ, X, Y, f, hf, hnot⟩
  apply hnot
  unfold OMA.S_mo_361098.Thunkable at hf ⊢
  have n1 : T₁.map (T₁.η.app Y) ≫ σ.app (T₁.obj Y) = σ.app Y ≫ T₂.map (T₁.η.app Y) :=
    σ.naturality (T₁.η.app Y)
  have n2 : T₁.map f ≫ σ.app (T₁.obj Y) = σ.app X ≫ T₂.map f := σ.naturality f
  have u1 : T₁.η.app Y ≫ σ.app Y = T₂.η.app Y := σ.app_η Y
  have u2 : T₁.η.app X ≫ σ.app X = T₂.η.app X := σ.app_η X
  calc (f ≫ σ.app Y) ≫ T₂.map (T₂.η.app Y)
      = f ≫ (σ.app Y ≫ T₂.map (T₁.η.app Y)) ≫ T₂.map (σ.app Y) := by
        rw [← u1, Functor.map_comp]
        simp only [Category.assoc]
    _ = (f ≫ T₁.map (T₁.η.app Y)) ≫ σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y) := by
        rw [← n1]
        simp only [Category.assoc]
    _ = T₁.η.app X ≫ (T₁.map f ≫ σ.app (T₁.obj Y)) ≫ T₂.map (σ.app Y) := by
        rw [hf]
        simp only [Category.assoc]
    _ = (T₁.η.app X ≫ σ.app X) ≫ T₂.map f ≫ T₂.map (σ.app Y) := by
        rw [n2]
        simp only [Category.assoc]
    _ = T₂.η.app X ≫ T₂.map (f ≫ σ.app Y) := by
        rw [u2, Functor.map_comp]
