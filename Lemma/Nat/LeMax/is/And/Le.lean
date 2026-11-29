import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.LeMax.is.And.Le)
- [mp](?lemma=Nat.LeMax.is.And.Le)
- [mpr](?lemma=Nat.LeMax.is.And.Le)
-/
@[path, mp, mpr]
private lemma main
  {x a b : ℝ} :
-- imply
  max a b ≤ x ↔ a ≤ x ∧ b ≤ x :=
-- proof
  max_le_iff


-- created on 2026-10-07
