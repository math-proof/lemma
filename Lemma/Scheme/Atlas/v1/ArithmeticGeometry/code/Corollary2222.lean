module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.RiemannRoch.Part6
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.RiemannRoch
open RiemannRochSpace CurveDivisor CurveWithOrd
public section


/--
[ell_eq_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Corollary2222.lean)
-/
@[path]
private lemma main
  [Field k]
  [Field F]
  [Algebra k F]
  [RiemannRochData C F k]
  {W : CurveDivisor C}
-- given
  (hW : IsCanonicalDivisor W) :
-- imply
  (divisorDim (F := F) (k := k) W : ℤ) = (genus (C := C) (F := F) (k := k) : ℤ) :=
-- proof
  canonical_divisorDim_eq_genus W hW


-- created on 2026-10-23
-- updated on 2026-11-30
