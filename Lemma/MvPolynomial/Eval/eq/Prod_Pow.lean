module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.AlgebraicGeometry.Curve.Evaluation
open CurveDivisor
public section


@[path]
private lemma main
  [CommGroup G]
  {f : C → G}
  {D : CurveDivisor C} :
-- imply
  eval f D = D.prod (fun P n ↦ f P ^ n) := by
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-11-29
