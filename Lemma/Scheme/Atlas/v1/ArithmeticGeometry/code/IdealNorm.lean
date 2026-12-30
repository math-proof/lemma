module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.ArithmeticGeometry.code.IdealNorm
open Ideal
open NumberField
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[idealNorm_span_singleton_numberField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/IdealNorm.lean)
-/
@[path]
private lemma main
  [Field K]
  [NumberField K]
  {α : RingOfIntegers K} :
-- imply
  idealNorm (Ideal.span {α}) = Int.natAbs (Algebra.norm ℤ α) :=
-- proof
  Ideal.absNorm_span_singleton α


-- created on 2026-10-23
-- updated on 2026-12-30