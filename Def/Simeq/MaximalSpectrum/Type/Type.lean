module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
@[expose] public section


/-- Corollary 1.27.6: in characteristic zero, a finite-dimensional bialgebra has no nonzero
primitive elements. -/
noncomputable def residueFieldEquivOfAlgClosed.{u}
    (k : Type u) [Field k] [IsAlgClosed k]
    (H : Type u) [CommRing H] [Algebra k H] [Module.Finite k H]
    (I : MaximalSpectrum H) : k ≃ₐ[k] (H ⧸ I.asIdeal) :=
  letI : IsDomain (H ⧸ I.asIdeal) := Ideal.Quotient.isDomain I.asIdeal
  letI : Module.Finite k (H ⧸ I.asIdeal) := Module.Finite.quotient k I.asIdeal
  letI : Algebra.IsIntegral k (H ⧸ I.asIdeal) := Algebra.IsIntegral.of_finite k _
  AlgEquiv.ofBijective (Algebra.ofId k (H ⧸ I.asIdeal))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
