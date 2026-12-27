import Mathlib
import Initialize.Tactic.Attr.Basic
import Syntax.Order.Sup


/--
[exist_tendsTo_sup](https://github.com/teorth/analysis/blob/main/Analysis/Section_8_4.lean)
-/
@[path]
private lemma main
  {E: Set ℝ}
-- given
  (hnon: E.Nonempty)
  (hbound: sup[x | x ∈ E] x < ∞) :
-- imply
  ∃ a : ℕ → ℝ, (∀ n, a n ∈ E) ∧ Filter.atTop.Tendsto a (nhds (sSup E)) := by
-- proof
  simp only [Set.image_id'] at hbound
  obtain ⟨a, _, ha, h⟩ := exists_seq_tendsto_sSup hnon hbound
  exact ⟨a, h, ha⟩


-- created on 2026-10-22
-- updated on 2026-12-23
