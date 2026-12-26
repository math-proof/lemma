module
public import Class.v1.Atlas.TensorCategories.code.QuasiTensorFunctorProjective.Part3
@[expose] public section


namespace CategoryTheory

section

open Category MonoidalCategory

variable (k : Type w) [Field k]
  (C : Type u) [Category.{v₁} C] [MonoidalCategory C] [Abelian C]

/-- The identity functor is additive. -/
instance identityAdditive : (𝟭 C).Additive where
  map_add := fun {_ _} _ _ => rfl

end

end CategoryTheory
