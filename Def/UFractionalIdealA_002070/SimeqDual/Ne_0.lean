module
public import Theorem.RingTheory.FractionalIdeal.Dual.Part2
@[expose] public section
open scoped nonZeroDivisors in


/-- Dual of a nonzero fractional ideal is its inverse submodule. -/
noncomputable def FractionalIdeal.dualEquivInv {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (I : FractionalIdeal A⁰ K) (hI : I ≠ 0) :
    Module.Dual A (I : Submodule A K) ≃ₗ[A]
      ((I⁻¹ : FractionalIdeal A⁰ K) : Submodule A K) :=
  (Submodule.dualEquivMulDualSubmodule (I : Submodule A K)
      (FractionalIdeal.coeToSubmodule_ne_bot.mpr hI)).trans
    (LinearEquiv.ofEq _ _
      (FractionalIdeal.coe_inv_eq_mul_dualSubmodule I hI).symm)
