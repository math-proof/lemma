import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Gt.is.Gt_0)
- [mpr](?lemma=Nat.Gt.of.Gt_0)
-/
@[path, mpr]
private lemma main
  {x y : ℝ} :
-- imply
  x > y ↔ x - y > 0 := by
-- proof
  exact sub_pos.symm


-- created on 2023-04-18
-- updated on 2026-10-26
