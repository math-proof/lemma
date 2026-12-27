module
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.DivisorsPicard
public import Def.v1.Atlas.AlgebraicGeometryI.code.LinearEquivDivisors.Part3
@[expose] public section


namespace Lec15PicardDivisorClass

open Module Polynomial LinearEquivDivisors in
/-- Degree of a Weil divisor; abbreviation for `WeilDivisor.degree`. -/
abbrev divisorDegree {Y : Type*} (D : DivisorsPicard.WeilDivisorGroup Y) : ℤ :=
  WeilDivisor.degree D

end Lec15PicardDivisorClass
