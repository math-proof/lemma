module
public import Def.v1.Atlas.TheoryOfComputation.code.SpaceComplexity.Part6
@[expose] public section


namespace SpaceComplexity

/-- Decidable equality on `GGState Γ`, inherited from `Fin 3 × List Γ`. -/
instance ggStateDecEq (Γ : Type) [DecidableEq Γ] : DecidableEq (GGState Γ) :=
  inferInstanceAs (DecidableEq (Fin 3 × List Γ))

end SpaceComplexity
