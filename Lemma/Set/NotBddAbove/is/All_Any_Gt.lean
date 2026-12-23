import Mathlib
import Syntax.Order.Sup
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_10
open Chapter9


/--
[unbounded_iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_9_10.lean)
-/
@[path]
private lemma main
  {X:Set ℝ} :
-- imply
  ¬ (sup[x : ℝ | x ∈ X] x < ∞) ↔ ∀ M, ∃ x ∈ X, x > M := by
-- proof
  simpa only [Set.image_id', Set.ofPred_mem_eq] using Chapter9.BddAbove.unbounded_iff X


-- created on 2026-10-20
