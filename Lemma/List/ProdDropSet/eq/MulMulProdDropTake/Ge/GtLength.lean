import Lemma.List.DropDrop.eq.Drop_Add
import Lemma.List.DropSet.eq.SetDrop.of.Ge
import Lemma.List.ProdSet.eq.MulProd_Mul_ProdDrop_Add_1.GtLength
import Lemma.List.TakeDrop.eq.DropTake
open List Nat


@[path, comm]
private lemma main
  [Monoid α]
  {s : List α}
-- given
  (h_len : s.length > i)
  (h_ge : i ≥ j)
  (n : α) :
-- imply
  ((s.set i n).drop j).prod = ((s.take i).drop j).prod * n * (s.drop (i + 1)).prod := by
-- proof
  rw [DropSet.eq.SetDrop.of.Ge h_ge]
  rw [ProdSet.eq.MulProd_Mul_ProdDrop_Add_1.GtLength (by grind)]
  rw [DropDrop.eq.Drop_Add]
  rw [TakeDrop.eq.DropTake]
  rw [Add_Add.eq.AddAdd]
  rw [EqAdd_Sub.of.Ge h_ge]
  rw [MulMul.eq.Mul_Mul]


-- created on 2026-08-01
-- updated on 2026-12-31
