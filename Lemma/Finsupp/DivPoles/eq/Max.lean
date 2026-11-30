module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.AlgebraicGeometry.Curve.EffectiveParts
open CurveDivisor
public section


@[path]
private lemma main
  {D : CurveDivisor C}
  {P : C} :
-- imply
  divPoles D P = max (-(D P)) 0 := by
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-11-29
