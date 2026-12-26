module
public import Theorem.v1.Atlas.TensorCategories.code.TensorExact.Part2
@[expose] public section


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The left dualization functor `Cᵒᵖ ⥤ C` is full, as the left adjoint mate is surjective. -/
instance leftDualizationFunctor_full :
    (leftDualizationFunctor (C := C)).Full where
  map_surjective {X Y} g := by
    obtain ⟨h, hh⟩ := (leftAdjointMateEquiv Y.unop X.unop).surjective g
    exact ⟨h.op, by simp [leftDualizationFunctor, ← leftAdjointMateEquiv_apply, hh]; rfl⟩

end

end CategoryTheory
