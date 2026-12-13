module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.EdgeExpansion
open BooleanAnalysis Bool


public abbrev BooleanAnalysis.flip_apply_ne
  {x : Fin n → Bool}
  {i j : Fin n}
-- given
  (h : j ≠ i) :
-- imply
  BooleanAnalysis.flip x i j = x[j] := by
-- proof
  simp [BooleanAnalysis.flip, Function.update_of_ne h]
  rfl

/--
[flip_apply_ne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/EdgeExpansion.lean)
-/
@[path]
private lemma main
  {x : Fin n → Bool}
  {i j : Fin n}
-- given
  (h : j ≠ i) :
-- imply
  BooleanAnalysis.flip x i j = x[j] :=
-- proof
  BooleanAnalysis.flip_apply_ne h


-- created on 2026-10-23
-- updated on 2026-12-14
