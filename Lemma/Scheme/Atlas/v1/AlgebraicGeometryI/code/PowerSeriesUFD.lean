module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[maximalIdeal_eq_span_X'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PowerSeriesUFD.lean)
-/
@[path]
private lemma main
  [Field k] :
-- imply
  IsLocalRing.maximalIdeal (PowerSeries k) = Ideal.span {(PowerSeries.X : PowerSeries k)} :=
-- proof
  PowerSeries.maximalIdeal_eq_span_X

/--
[maximalIdeal_eq_span_X'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PowerSeriesUFD.lean)
-/
public abbrev PowerSeriesUFD.maximalIdeal_eq_span_X' := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
