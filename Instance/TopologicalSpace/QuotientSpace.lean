module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section10.Part18
@[expose] public section


namespace BrouwerFixedPoint

/-- The quotient topology on `QuotientSpace X A`. -/
instance {X : Type u} [TopologicalSpace X] (A : Set X) :
    TopologicalSpace (QuotientSpace X A) :=
  instTopologicalSpaceQuotient

end BrouwerFixedPoint
