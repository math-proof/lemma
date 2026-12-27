module
public import Class.CategoryTheory.SurjectiveQuasiTensorFunctor.Type.Field.Type.Category.MonoidalCategory.Abelian.Type.Category.MonoidalCategory.Abelian
@[expose] public section


namespace CategoryTheory

section

open Category MonoidalCategory

variable (k : Type w) [Field k]
  (C : Type u) [Category.{v₁} C] [MonoidalCategory C] [Abelian C]

/-- The identity functor preserves epimorphisms. -/
instance identityPreservesEpi : (𝟭 C).PreservesEpimorphisms where
  preserves {_ _} _ hf := hf

end

end CategoryTheory
