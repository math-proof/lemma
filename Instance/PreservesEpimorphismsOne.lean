module
public import Class.v1.Atlas.TensorCategories.code.QuasiTensorFunctorProjective.Part3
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
