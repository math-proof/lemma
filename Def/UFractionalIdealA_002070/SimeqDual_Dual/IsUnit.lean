module
public import Mathlib.RingTheory.PicardGroup
@[expose] public section
open scoped nonZeroDivisors in


/-- Double dual of a unit fractional ideal is the ideal itself. -/
noncomputable def FractionalIdeal.doubleDualEquivOfIsUnit {A K : Type*} [CommRing A]
    [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (I : FractionalIdeal A⁰ K) (hI : IsUnit I) :
    Module.Dual A (Module.Dual A (I : Submodule A K)) ≃ₗ[A]
      (I : Submodule A K) :=
  letI : Module.Finite A (I : Submodule A K) :=
    Module.Finite.of_fg (FractionalIdeal.fg_of_isUnit I hI)
  have hcoe : IsUnit (I : Submodule A K) :=
    hI.map (FractionalIdeal.coeSubmoduleHom A⁰ K)
  letI : Module.Projective A (I : Submodule A K) :=
    Submodule.projective_of_isUnit hcoe
  (Module.evalEquiv A (I : Submodule A K)).symm
