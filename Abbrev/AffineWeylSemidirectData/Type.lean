module
public import Structure.v1.Atlas.Buildings.code.Reflection.AffineWeylSemidirectMulEquiv
@[expose] public section


namespace AffineWeylSemidirectData

/-- Shorthand for the abstract semidirect product type. -/
noncomputable abbrev SemiType {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : AffineWeylSemidirectData E) :=
  d.toAffineWeylGroupData.AffineWeylSemidirect

end AffineWeylSemidirectData
