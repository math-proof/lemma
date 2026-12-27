module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.AlgebraicGeometry.Curve.EffectiveParts
open CurveDivisor
public section


@[path]
private lemma main
  {D : CurveDivisor C} :
-- imply
  divZeros D - divPoles D = D := by
-- proof
  ext P
  exact posPart_sub_negPart (D P)


-- created on 2026-10-20
-- updated on 2026-11-29
