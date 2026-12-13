module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.EdgeExpansion
open BooleanAnalysis Bool


public abbrev BooleanAnalysis.flip_apply_same
  {x : Fin n → Bool}
  {i : Fin n} :
-- imply
  BooleanAnalysis.flip x i i = !x[i] := by
-- proof
  simp [BooleanAnalysis.flip]
  rfl

/--
[flip_apply_same](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/EdgeExpansion.lean)
-/
@[path]
private lemma main
  {x : Fin n → Bool}
  {i : Fin n} :
-- imply
  BooleanAnalysis.flip x i i = !x[i] := by
-- proof
  apply BooleanAnalysis.flip_apply_same


-- created on 2026-10-23
-- updated on 2026-12-14
