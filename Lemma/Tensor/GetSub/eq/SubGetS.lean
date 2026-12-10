import Lemma.Int.Sub.eq.Add_Neg
import Lemma.Tensor.GetAdd.eq.AddGetS
import Lemma.Tensor.GetNeg.eq.NegGet
open Int Tensor


@[path, fin]
private lemma main
  [SubNegMonoid α]
-- given
  (A B : Tensor α (m :: s))
  (i : Fin m) :
-- imply
  (A - B)[i] = A[i] - B[i] := by
-- proof
  simp [GetElem.getElem]
  rw [Sub.eq.Add_Neg]
  erw [GetAdd.eq.AddGetS.fin]
  have := GetNeg.eq.NegGet.fin (i := ⟨i, by simpa [Tensor.length] using i.isLt⟩) B
  simp at this
  erw [this]
  erw [Sub.eq.Add_Neg]
  rfl


-- created on 2025-12-08
-- updated on 2026-12-09
