import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Algebra.Field.Power
import Theorem.Analysis.Section_7_2.Part7
import Abbrev.Series.Series.Int
open Chapter7


/--
[sub_coe](https://github.com/teorth/analysis/blob/main/Analysis/Section_7_2.lean)
-/
@[path]
private lemma main
  {a b: ℕ → ℝ} :
-- imply
  (a:Series) - (b:Series) = (fun n ↦ a n - b n) :=
-- proof
  Chapter7.Series.sub_coe a b


-- created on 2026-10-20
