import Syntax.Order.Sup
import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_5.Part5
import Abbrev.ExtendedReal.ExtendedReal.SetReal
open Chapter5 hiding Real
open Chapter5.ExtendedReal


/--
[ExtendedReal.sSup_of_bounded](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_5.lean)
-/
@[path]
private lemma main
  {E: Set Chapter5.Real}
-- given
  (hnon: E.Nonempty)
  (hb: (sup[z | z ∈ E] z < ∞)) :
-- imply
  IsLUB E (sSup E) := by
-- proof
  simp only [Set.image_id'] at *
  exact Chapter5.ExtendedReal.sSup_of_bounded hnon hb


-- created on 2026-10-22
