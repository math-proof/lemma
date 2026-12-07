import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Gt.is.Lt_0)
- [mp](?lemma=Nat.Lt_0.of.Gt)
- [mpr](?lemma=Nat.Gt.of.Lt_0)
-/
@[path, mp, mpr]
private lemma main
  {x y : ℝ} :
-- imply
  x > y ↔ y - x < 0 := by
-- proof
  exact sub_neg.symm


-- created on 2023-06-19
-- updated on 2026-10-26
