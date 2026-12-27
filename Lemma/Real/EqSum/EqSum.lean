import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.RealERealENNReal
import Notation.Analysis.Real.Numbers


/--
[tsum_coe_ennreal_eq_top_of_tsum_eq_top](https://github.com/teorth/analysis/blob/main/Analysis/Misc/Real-EReal-ENNReal.lean)
-/
@[path]
private lemma main
  {f : α → ℝ₊}
-- given
  (h : ∑' i, f i = ⊤) :
-- imply
  ∑' i, (f i : EReal) = ⊤ :=
-- proof
  EReal.tsum_coe_ennreal_eq_top_of_tsum_eq_top h


-- created on 2026-10-20
-- updated on 2026-12-17
