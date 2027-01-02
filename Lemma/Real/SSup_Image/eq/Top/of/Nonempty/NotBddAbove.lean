import Syntax.Order.Sup
import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_5.Part5
import Theorem.Analysis.Section_5_epilogue.Part5
import Theorem.Analysis.Section_6_2.Part2
import Abbrev.SetEReal
import Abbrev.ExtendedReal.EReal
import Abbrev.ExtendedReal.ExtendedReal.SetReal
open EReal


/--
[EReal.sup_of_unbounded_nonempty](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_2.lean)
-/
@[path]
private lemma main
  {E: Set ℝ}
-- given
  (hunbound: ¬ (sup[z | z ∈ E] z < ∞))
  (hnon: E.Nonempty) :
-- imply
  sSup ((fun (x:ℝ) ↦ (x:EReal)) '' E) = ⊤ := by
-- proof
  simp only [Set.image_id'] at *
  exact EReal.sup_of_unbounded_nonempty hunbound hnon


-- created on 2026-10-22
