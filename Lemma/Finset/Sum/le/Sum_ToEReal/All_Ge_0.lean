import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.RealERealENNReal


/--
[finset_sum_le_tsum](https://github.com/teorth/analysis/blob/main/Analysis/Misc/Real-EReal-ENNReal.lean)
-/
@[path]
private lemma main
  {f : ℕ → ℝ}
  {t : Finset ℕ}
-- given
  (h₀ : ∀ n, f n ≥ 0) :
-- imply
  (∑ n ∈ t, f n : EReal) ≤ ∑' n, (f n).toEReal :=
-- proof
  EReal.finset_sum_le_tsum h₀ t


-- created on 2026-10-20
-- updated on 2026-12-30
