import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_1.Part9
import Theorem.Analysis.Section_5_3.Part12
import Theorem.Analysis.Section_5_epilogue.Part5
import Theorem.Analysis.Section_6_1.Part24
import Abbrev.Sequence.Prop.FunctionNatRat.FunctionNatRat
open Chapter6
open Chapter6.Sequence
open Chapter6.Sequence.IsCauchy


/--
[Sequence.IsCauchy.mk](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_1.lean)
-/
@[path]
private lemma main
  {n₀:ℤ}
  {a: {n // n ≥ n₀} → ℝ} :
-- imply
  (mk' n₀ a).IsCauchy
  ↔ ∀ ε > 0, ∃ N ≥ n₀, ∀ j ≥ N, ∀ k ≥ N, dist (mk' n₀ a j) (mk' n₀ a k) ≤ ε :=
-- proof
  Chapter6.Sequence.IsCauchy.mk a


-- created on 2026-10-22
