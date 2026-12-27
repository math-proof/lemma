module
public import Class.v1.Atlas.TensorCategories.code.QuasiTensorFunctorProjective.Part2
@[expose] public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory


namespace CategoryTheory

/-- If `End(𝟙_ C)` is nontrivial then the unit object of `C` is nonzero. -/
instance hasNonZeroUnit_of_nontrivial_endUnit
    (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [h : Nontrivial (End (𝟙_ C))] : HasNonZeroUnit C where
  unit_nonzero := by
    intro hZ
    exact absurd (⟨fun a b => by
      ext
      exact hZ.eq_of_src a.asHom b.asHom⟩ : Subsingleton (End (𝟙_ C)))
      (not_subsingleton (End (𝟙_ C)))

end CategoryTheory
