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
  0 ≤ divPoles D := by
-- proof
  apply negPart_nonneg D


-- created on 2026-10-20
-- updated on 2026-11-29
