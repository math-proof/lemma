import Lemma.Int.EqAbs_0.is.Eq_0
import Lemma.Int.GeAbs_0
import Lemma.Nat.Gt.is.Ge.et.Ne
open Int Nat


@[path]
private lemma main
  [AddGroup α] [LinearOrder α] [AddLeftMono α] [AddRightMono α]
  {a : α}
-- given
  (h : a ≠ 0) :
-- imply
  |a| > 0 := by
-- proof
  apply Gt.of.Ge.et.Ne (GeAbs_0 (a := a)) (NeAbs_0.of.Ne_0 h)


-- created on 2018-03-18
-- updated on 2026-12-30
