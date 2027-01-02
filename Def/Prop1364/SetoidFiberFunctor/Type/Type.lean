module
public import Theorem.v1.Atlas.TensorCategories.code.Proposition_1_36_4.Part3
@[expose] public section
open CategoryTheory
open TensorCategories in


/-- Setoid on FiberFunctor k C given by monoidal isomorphism. -/
noncomputable def Prop1364.fiberFunctorSetoid
    (k : Type*) [Field k]
    (C : Type*) [Category C] [MonoidalCategory C] [Abelian C] :
    Setoid (FiberFunctor k C) where
  r := Prop1364.FiberFunctorMonoidalIsomorphic
  iseqv := Prop1364.FiberFunctorMonoidalIsomorphic.equivalence
