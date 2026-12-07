import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Ne_0.is.Eq_odd)
- [mp](?lemma=Nat.Eq_odd.of.Ne_0)
- [mpr](?lemma=Nat.Ne_0.of.Eq_odd)
-/
@[path, mp, mpr]
private lemma main
  {n : ℤ} :
-- imply
  n % 2 ≠ 0 ↔ n % 2 = 1 := by
-- proof
  omega


-- created on 2020-01-27
-- updated on 2026-10-26
