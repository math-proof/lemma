module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.ArithmeticGeometry.code.Lemma2112
open RiemannRochSpace CurveWithOrd CurveDivisor
public section


/--
[ell_eq_one_iff_principal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Lemma2112.lean)
-/
@[path]
private lemma main
  {D : CurveDivisor C}
-- given
  (hdeg : degree C D = 0) :
-- imply
  divisorDim (F := F) (k := k) D = 1 ↔ IsPrincipal (F := F) D :=
-- proof
  divisorDim_degree_zero_iff (F := F) (k := k) D hdeg


-- created on 2026-10-23
-- updated on 2026-11-30
