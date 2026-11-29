import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Ge.is.Le_0)
- [mp](?lemma=Nat.Ge.is.Le_0)
- [mpr](?lemma=Nat.Ge.is.Le_0)
-/
@[path, mp, mpr]
private lemma main
  {x y : ℝ} :
-- imply
  x ≥ y ↔ y - x ≤ 0 := by
-- proof
  exact sub_nonpos.symm


-- created on 2023-06-19
-- updated on 2026-10-26
