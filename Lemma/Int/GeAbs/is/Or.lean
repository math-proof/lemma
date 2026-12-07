import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.GeAbs.is.Or)
- [mpr](?lemma=Int.GeAbs.of.Or)
-/
@[path, mpr]
private lemma main
  {x a : ℝ} :
-- imply
  |x| ≥ a ↔ x ≤ -a ∨ x ≥ a := by
-- proof
  exact le_abs'


-- created on 2022-01-07
-- updated on 2026-10-26
