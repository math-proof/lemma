module
public import Theorem.v1.Atlas.TensorCategories.code.TensorExact
@[expose] public section


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dualization functor `Cᵒᵖ ⥤ C` is full, as the right adjoint mate is surjective. -/
instance rightDualizationFunctor_full :
    (rightDualizationFunctor (C := C)).Full where
  map_surjective {X Y} g := by
    obtain ⟨h, hh⟩ := (rightAdjointMateEquiv Y.unop X.unop).surjective g
    exact ⟨h.op, by simp [rightDualizationFunctor, ← rightAdjointMateEquiv_apply, hh]; rfl⟩

end

end CategoryTheory
