import Mathlib
import Initialize.Tactic.Attr.Basic
import Syntax.Order.Sup


/--
[exist_tendsTo_sup_of_closed](https://github.com/teorth/analysis/blob/main/Analysis/Section_8_4.lean)
-/
@[path]
private lemma main
  {E: Set ℝ}
-- given
  (hnon: E.Nonempty)
  (hbound: sup[x | x ∈ E] x < ∞)
  (hclosed: IsClosed E) :
-- imply
  ∃ a : ℕ → ℝ, (∀ n, a n ∈ E) ∧ Filter.atTop.Tendsto a (nhds (sSup E)) := by
-- proof
  simp only [Set.image_id'] at hbound
  exact ⟨fun _ ↦ sSup E, fun _ ↦ hclosed.csSup_mem hnon hbound, tendsto_const_nhds⟩


-- created on 2026-10-22
-- updated on 2026-12-23
