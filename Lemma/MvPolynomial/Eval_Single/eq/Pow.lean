module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.AlgebraicGeometry.Curve.Evaluation
public import Lemma.MvPolynomial.Eval.eq.Prod_Pow
open CurveDivisor
open Finsupp
public section


@[path]
private lemma main
  [CommGroup G]
  {f : C → G}
  {P : C}
  {n : ℤ} :
-- imply
  eval f (Finsupp.single P n) = f P ^ n := by
-- proof
  rw [MvPolynomial.Eval.eq.Prod_Pow]
  exact Finsupp.prod_single_index (zpow_zero (f P))


-- created on 2026-10-20
-- updated on 2026-11-29
