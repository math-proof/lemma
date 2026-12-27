module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.AlgebraicGeometry.Curve.Evaluation
open CurveDivisor
public section


@[path]
private lemma main
  [CommGroup G]
  {f : C → G} :
-- imply
  eval f (0 : CurveDivisor C) = 1 := by
-- proof
  simp [eval]


-- created on 2026-10-20
-- updated on 2026-11-29
