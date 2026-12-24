import Lemma.Tensor.GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength
open Tensor Bool


/--
attribute generated:
- [path](?lemma=Tensor.GetSum_2.eq.SumGet__1)
- [fin](?lemma=Tensor.GetSum_2.eq.SumGet__1.fin)
-/
@[path, fin]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α [m, n, l])
  (i : Fin m) :
-- imply
  (X.sum 2)[i] = X[i].sum 1 := by
-- proof
  apply Eq.of.SEq
  have h_i := i.isLt
  have := GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.fin (d := 2) (s := [m, n, l]) (by simp) (by simp) h_i X
  simp at this
  simpa [GetElem.getElem]

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α [m, n, l])
  (i : Fin m) :
-- imply
  (X.sum 2)[i] = X[i].sum 1 := by
-- proof
  apply Eq.of.SEq
  have h_i := i.isLt
  have := GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.ndarray (d := 2) (s := [m, n, l]) (by simp) (by simp) h_i X
  simp at this
  simpa [GetElem.getElem]


-- created on 2025-07-12
-- updated on 2026-12-24
