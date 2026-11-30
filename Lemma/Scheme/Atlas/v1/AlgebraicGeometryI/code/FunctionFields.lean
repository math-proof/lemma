module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.FunctionFields
open Module Ideal
public section


/--
[morphismDegree_eq_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/FunctionFields.lean)
-/
@[path]
private lemma main
  {B A : Type*}
  [CommRing B]
  [IsDomain B]
  [CommRing A]
  [IsDomain A]
  [Algebra.IsAlgebraic B A] :
-- imply
  morphismDegree B A = finrank B A :=
-- proof
  Algebra.IsAlgebraic.finrank_of_isFractionRing B (FractionRing B) A (FractionRing A)


-- created on 2026-10-23
-- updated on 2026-11-30
