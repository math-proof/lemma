module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section8.Part4
@[expose] public section


namespace AlgebraicTopologyI

/-- The homology group of a naturally indexed chain complex inherits its abelian
group structure from the quotient construction. -/
noncomputable instance NatChainComplex.instAddCommGroupHomology
    (C : NatChainComplex) (n : ℕ) : AddCommGroup (C.homologyGroup n) :=
  QuotientAddGroup.Quotient.addCommGroup _

end AlgebraicTopologyI
