module
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.DegreePullback
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.DegreePullback
public import Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.RationalLineCriterion
public import Def.v1.Atlas.ArithmeticGeometry.code.RationalLineCriterion
public import Def.v1.Atlas.ArithmeticGeometry.code.Divisors.Part3
public import Abbrev.Type.Type.Type
@[expose] public section


namespace ClosedPoint

abbrev RationalDivisor (G : Type*) (C : Type*) [Group G] [MulAction G C] :=
  ClosedPoint G C →₀ ℤ

end ClosedPoint
