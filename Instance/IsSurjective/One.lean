module
public import Class.v1.Atlas.TensorCategories.code.QuasiTensorFunctorProjective.Part3
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k]
  (C : Type u) [Category.{v₁} C] [MonoidalCategory C] [Abelian C]

/-- The identity functor on `C` is surjective: every object is a subquotient of itself
via the identity morphism. -/
instance identityIsSurjective : Functor.IsSurjective (𝟭 C) where
  surj Y := by
    refine ⟨Y, Y, 𝟙 Y, 𝟙 Y, ?_, ?_⟩
    · exact instMonoId Y
    · exact instEpiId Y

end

end CategoryTheory
