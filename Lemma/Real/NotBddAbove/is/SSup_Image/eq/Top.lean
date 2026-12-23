import Syntax.Order.Sup
import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_9_10
open Chapter9


/--
[unbounded_iff'](https://github.com/teorth/analysis/blob/main/Analysis/Section_9_10.lean)
-/
@[path]
private lemma main
  {X:Set ℝ} :
-- imply
  ¬ (sup[z | z ∈ X] z < ∞) ↔ sSup ((fun x:ℝ ↦ (x:EReal)) '' X) = ⊤ := by
-- proof
  simp only [Set.image_id'] at *
  exact Chapter9.BddAbove.unbounded_iff' X


-- created on 2026-10-20
