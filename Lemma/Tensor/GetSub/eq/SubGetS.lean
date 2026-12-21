import Lemma.Tensor.GetAdd.eq.AddGetS
import Lemma.Tensor.GetNeg.eq.NegGet
open Int Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetSub.eq.SubGetS)
- [fin](?lemma=Tensor.GetSub.eq.SubGetS.fin)
-/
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
  have := GetNeg.eq.NegGet.fin (X := B) (i := ⟨i, by simp [Tensor.length]⟩)
  simp at this
  erw [this]
  erw [Sub.eq.Add_Neg]
  rfl

@[path]
private lemma ndarray
  [SubNegMonoid α]
-- given
  (A B : NDArray α (m :: s))
  (i : Fin m) :
-- imply
  (A - B)[i] = A[i] - B[i] :=
-- proof
  rfl


-- created on 2025-12-08
-- updated on 2026-12-21
