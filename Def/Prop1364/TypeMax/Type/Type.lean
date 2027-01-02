module
public import Def.Prop1364.SetoidFiberFunctor.Type.Type
@[expose] public section
open CategoryTheory


/-- The set of monoidal isomorphism classes of fiber functors on C. -/
def Prop1364.FiberFunctorIsoClasses
    (k : Type*) [Field k]
    (C : Type*) [Category C] [MonoidalCategory C] [Abelian C] :=
  Quotient (Prop1364.fiberFunctorSetoid k C)
