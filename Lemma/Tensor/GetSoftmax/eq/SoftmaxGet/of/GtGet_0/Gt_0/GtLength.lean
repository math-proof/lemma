import Lemma.Tensor.GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength)
- [fin](?lemma=Tensor.GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength.fin)
-/
@[path, fin]
private lemma main
  [Exp α]
  {d i : ℕ}
-- given
  (h_s : s.length > d)
  (h_d : d > 0)
  (h_i : i < s[0])
  (X : Tensor α s) :
-- imply
  let h_shape := LengthSoftmax.eq.Length X d
  let h_i : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0]
  (X.softmax d)[i] = X[i].softmax (d - 1) := by
-- proof
  intro h_shape h_i'
  cases d with
  | zero =>
    contradiction
  | succ d =>
    apply GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length h_s h_i

@[path]
private lemma ndarray
  [Exp α] [NeZero (d : ℕ)]
  {i : ℕ}
-- given
  (h_s : s.length > d)
  (h_i : i < s[0])
  (X : NDArray α s) :
-- imply
  let := LengthSoftmax.eq.Length.ndarray X d
  let h_i : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]
  (X.softmax d)[i] = X[i].softmax (d - 1) := by
-- proof
  intro _ h_i'
  cases d with
  | zero =>
    exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ d =>
    apply GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length.ndarray h_s h_i


-- created on 2025-10-08
-- created on 2025-11-30
-- updated on 2026-12-31
