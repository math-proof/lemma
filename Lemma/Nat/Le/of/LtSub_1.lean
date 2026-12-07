module
public import Lemma.Nat.NotLe.is.Gt
public import Lemma.Nat.Le_Sub_1.of.Lt
public import Lemma.Nat.Lt.of.Lt.Le
open Nat


/--
attribute generated:
- [path](?lemma=Nat.Le.of.LtSub_1)
- [comm 1](?lemma=Nat.Ge.of.Gt_Sub_1)
-/
@[path, comm 1]
private lemma main
  [IntegerRing Z]
  {x y : Z}
-- given
  (h : x - 1 < y) :
-- imply
  x ≤ y := by
-- proof
  by_contra h'
  have hgt := Gt.of.NotLe h'
  have hge := GeSub_1.of.Gt hgt
  have := Lt.of.Lt.Le h hge
  simp at this


-- created on 2025-05-05
-- updated on 2026-12-07
