module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section8.Part3
@[expose] public section


namespace AlgebraicTopologyI

/-- The relative chain group `S_n(X, A)` inherits an abelian group structure from the
quotient. -/
instance RelativeSingularChains.instAddCommGroup
    (n : ℕ) (X : Type*) [TopologicalSpace X] (A : Set X) :
    AddCommGroup (RelativeSingularChains n X A) :=
  inferInstanceAs (AddCommGroup (SingularChains n X ⧸ (singularChainsInclusion n X A).range))

end AlgebraicTopologyI
