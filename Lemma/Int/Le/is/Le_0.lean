import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.Le.is.Le_0)
- [mp](?lemma=Int.Le.is.Le_0)
- [mpr](?lemma=Int.Le.is.Le_0)
-/
@[path, mp, mpr]
private lemma main
  {x y : ℝ} :
-- imply
  x ≤ y ↔ x - y ≤ 0 := by
-- proof
  exact sub_nonpos.symm


-- created on 2023-04-18
-- updated on 2026-10-26
