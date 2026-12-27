import Initialize.Tactic.Attr.Basic
import Notation.Analysis.Real.Numbers


/--
If an ENNReal is strictly below ⊤, it comes from a real
(|x| < ∞ for nonnegative x is x < ⊤).
-/
@[path]
private lemma main
  {x : ℝ₊}
-- given
  (h : x < ⊤) :
-- imply
  x ∈ Set.range ENNReal.ofReal := by
-- proof
  refine ⟨x.toReal, ?_⟩
  exact ENNReal.ofReal_toReal h.ne


-- created on 2020-04-02
-- updated on 2026-12-17
