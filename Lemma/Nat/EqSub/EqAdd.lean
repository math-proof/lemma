module
public import Lemma.Nat.EqSubAdd
open Nat


/--
attribute generated:
- [path](?lemma=Nat.EqSub.EqAdd)
- [comm](?lemma=Nat.Eq_Sub.of.EqAdd)
-/
@[path, comm]
private lemma main
  {x y d : ℕ}
-- given
  (h : d + x = y) :
-- imply
  y - x = d := by
-- proof
  rw [← h]
  rw [EqSubAdd]

@[path, comm]
private lemma left
  {x y d : ℕ}
-- given
  (h : d + x = y) :
-- imply
  y - d = x := by
-- proof
  rw [← h]
  rw [EqSubAdd.left]


-- created on 2025-04-16
-- updated on 2026-12-07
