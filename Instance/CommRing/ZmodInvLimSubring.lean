module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.PadicNumbers.Part5

public section

namespace PadicIntegers

noncomputable section

variable (p : ℕ) [Fact p.Prime]

instance instCommRingZmodInvLimSubring : CommRing (zmodInvLimSubring p) :=
  inferInstance

end
end PadicIntegers
