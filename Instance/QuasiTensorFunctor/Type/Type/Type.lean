module
public import Class.CategoryTheory.SurjectiveQuasiTensorFunctor.Type.Field.Type.Category.MonoidalCategory.Abelian.Type.Category.MonoidalCategory.Abelian
public import Instance.AdditiveOne
public import Instance.PreservesMonomorphismsOne
public import Instance.PreservesEpimorphismsOne
@[expose] public section


namespace CategoryTheory

section

open Category MonoidalCategory

variable (k : Type w) [Field k]
  (C : Type u) [Category.{v₁} C] [MonoidalCategory C] [Abelian C]

/-- The identity functor on a `k`-linear abelian monoidal category is a quasi-tensor
functor. -/
instance identityQuasiTensorFunctor [Linear k C] :
    QuasiTensorFunctor k C C where
  F := 𝟭 C
  monoidal := inferInstance
  additive := identityAdditive C
  preservesMono := identityPreservesMono C
  preservesEpi := identityPreservesEpi C

end

end CategoryTheory
