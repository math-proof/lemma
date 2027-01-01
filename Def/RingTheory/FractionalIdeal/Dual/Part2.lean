/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/Dual.lean -/

module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.PicardGroup
public import Theorem.RingTheory.FractionalIdeal.Dual.Part2

@[expose] public section

@[expose] noncomputable section

open scoped nonZeroDivisors
open Module

/-! # Duals of submodules of the fraction field -/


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

