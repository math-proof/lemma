module
public import Def.v1.Atlas.ArithmeticGeometry.code.Divisors.Part7
public import Abbrev.Type.Type.Type
@[expose] public section


namespace ClosedPoint.CurveWithOrd

abbrev PicardGroup (C : Type*) (F : Type*) [Field F] [FunctionFieldCurve C F] :=
  CurveDivisor C ⧸ principalDivisors (C := C) (F := F)

end ClosedPoint.CurveWithOrd
