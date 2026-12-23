import Def.Order.Miscellaneous
import Initialize.Tactic.Attr.Basic
import Instance.Coe.Int.Nat


@[path]
private lemma main
-- given
  (k : ℕ) (z : ℤ) :
-- imply
  (((k : ℤ) + clip z (-k) k : ℤ) : ℕ) < 2 * k + 1 := by
-- proof
  unfold clip
  omega


-- created on 2026-12-22
