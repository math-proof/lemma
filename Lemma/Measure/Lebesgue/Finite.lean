import Mathlib
import Initialize.Tactic.Attr.Basic
open Set
open scoped ENNReal


open MeasureTheory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/--
[exists_gt_not_mem_of_volume_lt_top](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/MeasureTheory/Measure/Lebesgue/Empty.Finite.lean)
-/
@[path]
private lemma exists_gt_not_mem_of_volume_lt_top
  {E : Set ℝ}
  {X : ℝ}
-- given
  (hE : volume E < ∞) :
-- imply
  ∃ x : ℝ, X < x ∧ x ∉ E := by
-- proof
  by_contra! h
  have hmono : volume (Ioi X) ≤ volume E := measure_mono fun x hx ↦ h x hx
  have htop : (∞ : ENNReal) ≤ volume E := by
    simpa only [Real.volume_Ioi] using hmono
  exact (not_lt_of_ge htop) hE


-- created on 2026-10-20
-- updated on 2026-10-26
