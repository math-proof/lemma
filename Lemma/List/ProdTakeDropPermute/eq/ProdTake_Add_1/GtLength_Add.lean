import Lemma.List.ProdTake_Add_1.eq.Mul_ProdTakeDrop.Lt_Length
import Lemma.List.ProdTakeDropPermute.eq.Mul_ProdTakeDrop.GtLength_Add
open List


@[path, comm]
private lemma main
  [CommMonoid α]
  {s : List α}
-- given
  (h : s.length > i + d) :
-- imply
  (((s.permute ⟨i + d, h⟩ (-d)).drop i).take (d + 1)).prod = ((s.drop i).take (d + 1)).prod := by
-- proof
  simp [ProdTakeDropPermute.eq.Mul_ProdTakeDrop.GtLength_Add h]
  rw [ProdTake_Add_1.eq.Mul_ProdTakeDrop.Lt_Length h]


-- created on 2025-10-29
-- updated on 2026-12-31
