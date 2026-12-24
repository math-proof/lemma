import Lemma.Tensor.GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength)
- [fin](?lemma=Tensor.GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.fin)
- [cast](?lemma=Tensor.GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength)
- [cast.fin](?lemma=Tensor.GetSum.eq.Cast_SumGet.of.GtGet_0.Gt_0.GtLength.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Add α] [Zero α]
  {d i : ℕ}
-- given
  (h_s : s.length > d)
  (h_d : d > 0)
  (h_i : i < s[0])
  (X : Tensor α s) :
-- imply
  let h_shape := LengthSum.eq.Length.of.Gt_0.GtLength (by grind) (by grind) (d := d) X
  let h_i : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0 (by grind)]
  (X.sum d)[i] ≃ X[i].sum (d - 1) := by
-- proof
  intro h_shape h_i'
  cases d with
  | zero =>
    contradiction
  | succ d =>
    apply GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length h_s h_i

@[path, cast]
private lemma ndarray
  [Add α] [Zero α]
  {d i : ℕ}
-- given
  (h_s : s.length > d)
  (h_d : d > (0 : ℕ))
  (h_i : i < s[0])
  (X : NDArray α s) :
-- imply
  let h_shape := LengthSum.eq.Length.of.Gt_0.GtLength.ndarray (by grind) (by grind) (d := d) X
  let h_i : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0.ndarray (by grind)]
  (X.sum d)[i] ≃ X[i].sum (d - 1) := by
-- proof
  intro h_shape h_i'
  clear h_shape
  cases d with
  | zero =>
    exact absurd h_d (Nat.lt_irrefl 0)
  | succ d =>
    apply GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length.ndarray h_s h_i


-- created on 2025-06-22
-- updated on 2026-12-23
