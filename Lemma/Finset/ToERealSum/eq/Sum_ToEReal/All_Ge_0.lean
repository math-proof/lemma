import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.RealERealENNReal


/--
[coe_finset_sum](https://github.com/teorth/analysis/blob/main/Analysis/Misc/Real-EReal-ENNReal.lean)
-/
@[path]
private lemma main
  {s : Finset α}
  {f : α → ℝ}
-- given
  (h₀ : ∀ a ∈ s, f a ≥ 0) :
-- imply
  (∑ a ∈ s, f a).toEReal = ∑ a ∈ s, (f a).toEReal :=
-- proof
  EReal.coe_finset_sum h₀


-- created on 2026-10-20
-- updated on 2026-12-30
