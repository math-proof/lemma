import Lemma.Tensor.GetSum_2.eq.SumGet__1
open Tensor Bool


/--
attribute generated:
- [path](?lemma=Tensor.GetSum_2.eq.SumGet__0)
- [fin](?lemma=Tensor.GetSum_2.eq.SumGet__0.fin)
-/
@[path, fin]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α [m, n, l])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (X.sum 2)[i][j] = X[i][j].sum 0 := by
-- proof
  have h_j := j.isLt
  apply Eq.of.SEq ((SEqGetS.of.SEq.GtLength h_j (SEq.of.Eq (GetSum_2.eq.SumGet__1 X i))).trans (GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength (d := 1) (s := [m, n, l].tail) (by simp) (by simp) h_j X[i]))

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α [m, n, l])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (X.sum 2)[i][j] = X[i][j].sum 0 := by
-- proof
  have h_j := j.isLt
  apply Eq.of.SEq ((SEqGetS.of.SEq.GtLength.ndarray h_j (SEq.of.Eq (GetSum_2.eq.SumGet__1.ndarray X i))).trans (GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.ndarray (d := 1) (s := [m, n, l].tail) (by simp) (by simp) h_j X[i]))


-- created on 2025-07-12
-- updated on 2026-12-24
