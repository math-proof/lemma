module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.ModularForms.MeromorphicAtCusps
open scoped UpperHalfPlane MatrixGroups
open ModularFunction


/--
[IsMeromorphicAtCusps.at_infty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/MeromorphicAtCusps.lean)
-/
@[path]
private lemma main
  {f : ℍ → ℂ}
-- given
  (hf : IsMeromorphicAtCusps f) :
-- imply
  IsMeromorphicAtInfty f := by
-- proof
  simpa using hf 1


-- created on 2026-10-20
-- updated on 2026-12-10
