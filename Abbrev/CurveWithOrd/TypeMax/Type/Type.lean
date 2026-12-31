module
public import Structure.ClosedPoint.CurveWithOrd.FunctionFieldPlace.ValuationSubring.IsPrincipalIdealRingValuationSubring.NotIsFieldValuationSubring.Let
@[expose] public section


namespace ClosedPoint.CurveWithOrd

abbrev FunctionFieldDivisor (F : Type*) [Field F] (k : Type*) [Field k] :=
  FunctionFieldPlace F k →₀ ℤ

end ClosedPoint.CurveWithOrd
