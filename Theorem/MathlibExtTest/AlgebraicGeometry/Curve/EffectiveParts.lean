/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/AlgebraicGeometry/Curve/EffectiveParts.lean -/
module

public import Def.AlgebraicGeometry.Curve.EffectiveParts
public import Lemma.Scheme.DivZeros.eq.Max0
public import Lemma.Scheme.DivPoles.eq.Max
public import Lemma.Scheme.DivZeros.ge.Zero
public import Lemma.Scheme.DivPoles.ge.Zero
public import Lemma.Scheme.EqSubDivZerosDivPoles
open Finsupp

public section

namespace CurveDivisor

variable {C : Type*} [DecidableEq C]

example (D : CurveDivisor C) (P : C) : divZeros D P = max (D P) 0 := by
  simp

example (D : CurveDivisor C) (P : C) : divPoles D P = max (-(D P)) 0 := by
  simp

example (D : CurveDivisor C) : 0 ≤ divZeros D :=
  Scheme.DivZeros.ge.Zero

example (D : CurveDivisor C) : 0 ≤ divPoles D :=
  Scheme.DivPoles.ge.Zero

example (D : CurveDivisor C) : divZeros D - divPoles D = D := by
  simp

example (P : C) : divZeros (Finsupp.single P (5 : ℤ) : CurveDivisor C) P = 5 := by
  simp

example (P : C) : divPoles (Finsupp.single P (5 : ℤ) : CurveDivisor C) P = 0 := by
  simp

example (P : C) : divZeros (Finsupp.single P (-7 : ℤ) : CurveDivisor C) P = 0 := by
  simp

example (P : C) : divPoles (Finsupp.single P (-7 : ℤ) : CurveDivisor C) P = 7 := by
  simp

end CurveDivisor
