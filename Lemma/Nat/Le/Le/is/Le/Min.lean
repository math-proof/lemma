import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Le.Le.is.Le.Min)
- [mp](?lemma=Nat.Le.Min.of.Le.Le)
- [mpr](?lemma=Nat.Le.Le.of.Le.Min)
-/
@[path, mp, mpr]
private lemma main
  {x a b : ℝ} :
-- imply
  x ≤ a ∧ x ≤ b ↔ x ≤ min a b := by
-- proof
  exact le_min_iff.symm


-- created on 2022-01-03
-- updated on 2026-10-26
