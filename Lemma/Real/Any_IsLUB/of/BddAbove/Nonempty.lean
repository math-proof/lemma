import Syntax.Order.Sup
import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_5.Part5
import Abbrev.ExtendedReal.ExtendedReal.SetReal
open Chapter5 hiding Real
open Chapter5.Real


/--
[Real.LUB_exist](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_5.lean)
-/
@[path]
private lemma main
  {E: Set Chapter5.Real}
-- given
  (hE: Set.Nonempty E)
  (hbound: (sup[z | z ∈ E] z < ∞)) :
-- imply
  ∃ S, IsLUB E S := by
-- proof
  simp only [Set.image_id'] at *
  exact Chapter5.Real.LUB_exist hE hbound


-- created on 2026-10-22
