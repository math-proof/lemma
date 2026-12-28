module
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.PadicNumbers.Part3
public import Instance.CommRing.InverseLimitRingZmodRingInverseSystem
public import Structure.DiscreteValuation.Function_WithTopInt.All_IffEqS.All_EqVal_AddValS.All_LeMin_Val_ValAdd
@[expose] public section


namespace DiscreteValuation

section

variable {R : Type*} [CommRing R] (v : DiscreteValuation R)

instance : CoeFun (DiscreteValuation R) (fun _ => R → WithTop ℤ) where
  coe v := v.val

end

end DiscreteValuation
