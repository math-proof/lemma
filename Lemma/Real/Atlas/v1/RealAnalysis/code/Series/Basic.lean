module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.RealAnalysis.code.Series.Basic
open Real_Analysis Real_Analysis.Series
open Filter Finset
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[abs_convergent_rearrangement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Series/Basic.lean)
-/
@[path]
private lemma main
  {x : ℕ → ℝ}
  {σ : ℕ ≃ ℕ}
-- given
  (habs : Summable (fun n => |x n|))
  (hsum : HasSum x s) :
-- imply
  Summable (fun n => |x (σ n)|) ∧ HasSum (x ∘ σ) s := by
-- proof
  exact ⟨(Equiv.summable_iff σ).mpr habs, (Equiv.hasSum_iff σ).mpr hsum⟩
open Filter Finset


-- created on 2026-10-23
-- updated on 2026-12-30