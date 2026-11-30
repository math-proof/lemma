module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProjectionTheory.code.LargeSieveCorollary
open Finset Real LargeSieve
public section


/--
[avgDeviationMod_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/LargeSieveCorollary.lean)
-/
@[path]
private lemma main
  {A : Finset ℕ}
  {p : ℕ} :
-- imply
  0 ≤ avgDeviationMod A p := by
-- proof
  unfold avgDeviationMod
  split_ifs with hp
  · linarith
  ·
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun a _ => abs_nonneg _)


-- created on 2026-10-23
-- updated on 2026-11-30
