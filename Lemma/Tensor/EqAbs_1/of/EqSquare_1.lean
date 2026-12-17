import Lemma.Tensor.EqItem1'1
import Lemma.Tensor.ItemAbs.eq.AbsItem
import Lemma.Tensor.ItemSquare.eq.SquareItem
open Tensor


@[path]
private lemma main
  [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
  {a : Tensor α []}
-- given
  (h : a² = 1) :
-- imply
  |a| = 1 := by
-- proof
  apply Eq.of.Item
  rw [ItemAbs.eq.AbsItem, EqItem1'1]
  have hs : a.item² = 1 := by
    have := congrArg Tensor.item h
    rwa [ItemSquare.eq.SquareItem, EqItem1'1] at this
  rw [← abs_one]
  apply (abs_eq_iff_mul_self_eq (a := a.item) (b := (1 : α))).2
  simpa [pow_two] using hs

@[path]
private lemma ndarray
  [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
  {a : NDArray α []}
-- given
  (h : a² = 1) :
-- imply
  |a| = 1 := by
-- proof
  apply Eq.of.Item.ndarray
  rw [ItemAbs.eq.AbsItem.ndarray, EqItem1'1.ndarray]
  have hs : a.item² = 1 := by
    have := congrArg NDArray.item h
    rwa [ItemSquare.eq.SquareItem.ndarray, EqItem1'1.ndarray] at this
  rw [← abs_one]
  apply (abs_eq_iff_mul_self_eq (a := a.item) (b := (1 : α))).2
  simpa [pow_two] using hs


-- created on 2026-09-07
-- updated on 2026-12-15
