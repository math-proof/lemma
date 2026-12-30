module
public import Abbrev.LongExactDerived.TypeAdd_1.ModuleCat
@[expose] public section


namespace LongExactDerived

abbrev ProjectiveResolutionRMod.complex' {R : Type v} [Ring R] {M : ModuleCat.{v} R}
    (P : ProjectiveResolutionRMod M) : ChainComplex (ModuleCat.{v} R) ℕ :=
  P.complex

end LongExactDerived
