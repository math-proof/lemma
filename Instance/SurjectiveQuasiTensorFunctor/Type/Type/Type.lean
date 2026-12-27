module
public import Class.CategoryTheory.SurjectiveQuasiTensorFunctor.Type.Field.Type.Category.MonoidalCategory.Abelian.Type.Category.MonoidalCategory.Abelian
public import Instance.QuasiTensorFunctor.Type.Type.Type
public import Instance.IsSurjective.One
@[expose] public section


namespace CategoryTheory

section

open Category MonoidalCategory

variable (k : Type w) [Field k]
  (C : Type u) [Category.{v₁} C] [MonoidalCategory C] [Abelian C]

/-- The identity functor is a surjective quasi-tensor functor. -/
instance identitySurjectiveQuasiTensorFunctor [Linear k C] :
    SurjectiveQuasiTensorFunctor k C C where
  surjective := identityIsSurjective C

end

end CategoryTheory
