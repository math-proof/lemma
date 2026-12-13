module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.EdgeExpansion
open BooleanAnalysis Bool


public abbrev BooleanAnalysis.edgeExpansion_empty
  {n : ℕ} :
-- imply
  edgeExpansion n (∅ : Finset (Fin n → Bool)) = 0 := by
-- proof
  simp [edgeExpansion]

/--
[edgeExpansion_empty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/EdgeExpansion.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  edgeExpansion n (∅ : Finset (Fin n → Bool)) = 0 := by
-- proof
  apply BooleanAnalysis.edgeExpansion_empty


-- created on 2026-10-23
-- updated on 2026-12-14
