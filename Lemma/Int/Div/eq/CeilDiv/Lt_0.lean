import Lemma.Int.EqCeil.is.Lt.et.Le
import Lemma.Int.DivMod.gt.Neg1.Lt_0
import Lemma.Nat.Gt_Add.of.Eq_Add.Gt
import Lemma.Int.LeDivS.of.Lt_0
open Int Nat


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
  {n d : ℤ}
-- given
  (h : d < 0) :
-- imply
  n / d = ⌈n / (d : α)⌉ := by
-- proof
  apply Eq.symm
  rw [EqCeil.is.Lt.et.Le]
  constructor
  have h_Eq := Div.eq.AddDiv___Mod n d (α := α)
  have := DivMod.gt.Neg1.Lt_0 (n := n) h (α := α)
  have := Gt_Add.of.Eq_Add.Gt h_Eq this
  rwa [Add_Neg.eq.Sub] at this
  exact LeDivS.of.Lt_0 h


-- created on 2025-03-20
