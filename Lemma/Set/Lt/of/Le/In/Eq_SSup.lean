import Mathlib
import Syntax.Order.Sup
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Abbrev.ExtendedReal.ExtendedReal.SetReal
open BoundedInterval


/--
[lt_sSup_of_ne_sSup](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_1.lean)
-/
@[path]
private lemma main
  {X : Set ℝ}
  {x b : ℝ}
  {hBddAbove : sup[x : ℝ | x ∈ X] x < ∞}
-- given
  (hb : b = sSup X)
  (hb_notin : b ∉ X)
  (hx : x ∈ X)
  (hx_le_b : x ≤ b) :
-- imply
  x < b :=
-- proof
  lt_sSup_of_ne_sSup (by simpa only [Set.image_id', Set.ofPred_mem_eq] using hBddAbove) hb hb_notin hx hx_le_b


-- created on 2026-10-22
