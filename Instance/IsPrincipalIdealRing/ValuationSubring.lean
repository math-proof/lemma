module
public import Structure.v1.Atlas.ArithmeticGeometry.code.Divisors.Part2
public import Abbrev.Type.Type.Type
@[expose] public section


namespace ClosedPoint.CurveWithOrd.FunctionFieldPlace

section

variable {G : Type*} {C : Type*} [Group G] [MulAction G C]
variable {C : Type*} {F : Type*} [Field F] [FunctionFieldCurve C F]
variable {F : Type*} [Field F] {k : Type*} [Field k]

instance (P : FunctionFieldPlace F k) : IsPrincipalIdealRing P.valuationSubring :=
  P.isPrincipalIdealRing

end

end ClosedPoint.CurveWithOrd.FunctionFieldPlace
