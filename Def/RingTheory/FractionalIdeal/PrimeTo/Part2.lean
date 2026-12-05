/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/FractionalIdeal/PrimeTo.lean -/

module

public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Theorem.RingTheory.FractionalIdeal.PrimeTo.Part2

@[expose] public section

open scoped nonZeroDivisors

@[expose] noncomputable section

/-!
# Fractional ideals prime to an ideal

A fractional ideal is prime to an ideal when it becomes the unit ideal after localization at
every prime containing that ideal. The invertible fractional ideals with this property form a
subgroup.
-/


namespace FractionalIdeal

variable {A : Type*} [CommRing A] [IsDomain A]

/-- The subgroup of invertible fractional ideals prime to J. -/
def unitsPrimeTo (J : Ideal A) :
    Subgroup (FractionalIdeal A⁰ (FractionRing A))ˣ where
  carrier := {u | (u : FractionalIdeal A⁰ (FractionRing A)).IsPrimeTo J}
  one_mem' := isPrimeTo_one J
  mul_mem' := fun ha hb => by
    intro p _ hp
    rw [Units.val_mul, FractionalIdeal.extended_mul, ha p hp, hb p hp, one_mul]
  inv_mem' := fun {u} hu => by
    intro p _ hp
    have h1 : FractionalIdeal.extended (FractionRing A)
      (nonZeroDivisors_le_comap_algebraMap_atPrime p)
      (↑(u * u⁻¹) : FractionalIdeal A⁰ (FractionRing A)) = 1 := by
      rw [mul_inv_cancel, Units.val_one, FractionalIdeal.extended_one]
    rwa [Units.val_mul, FractionalIdeal.extended_mul, hu p hp, one_mul] at h1

end FractionalIdeal
