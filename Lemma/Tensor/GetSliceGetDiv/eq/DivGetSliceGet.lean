import Lemma.Tensor.GetSliceDiv.eq.DivGetSlice
open Tensor
set_option maxHeartbeats 500000


attribute [local irreducible] List.prod

/--
attribute generated:
- [path](?lemma=Tensor.GetSliceGetDiv.eq.DivGetSliceGet)
- [fin](?lemma=Tensor.GetSliceGetDiv.eq.DivGetSliceGet)
-/
@[path, fin]
private lemma main
  [Div α]
-- given
  (X : Tensor α [n, m])
  (a : α)
  (i : Fin n)
  (j k : ℕ) :
-- imply
  (X / a)[i][j:k] = X[i][j:k] / a := by
-- proof
  simp [GetElem.getElem]
  have h := GetDiv.eq.DivGet.scalar.fin (X := X) (a := a) (i := i)
  simp at h
  erw [h]
  apply GetSliceDiv.eq.DivGetSlice


-- created on 2026-08-18
-- updated on 2026-08-27
