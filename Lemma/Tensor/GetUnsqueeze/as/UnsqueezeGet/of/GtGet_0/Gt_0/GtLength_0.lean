import Lemma.Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0)
- [fin](?lemma=Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin)
- [cast](?lemma=Tensor.GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0)
- [cast.fin](?lemma=Tensor.GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
-- given
  (h_s : s.length > 0)
  (h : d > 0)
  (h_i : i < s[0])
  (X : Tensor α s) :
-- imply
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0 h_s]
  have : i < (X.unsqueeze d).length := by rwa [LengthUnsqueeze.eq.Length.of.Gt_0 h]
  (X.unsqueeze d)[i] ≃ X[i].unsqueeze (d - 1) := by
-- proof
  intro h_length
  cases d with
  | zero =>
    contradiction
  | succ d =>
    apply GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0 (by linarith) h_i

@[path, cast]
private lemma ndarray
-- given
  (h_s : s.length > 0)
  (h : d > 0)
  (h_i : i < s[0])
  (X : NDArray α s) :
-- imply
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0.ndarray h_s]
  have : i < (X.unsqueeze d).length := by rwa [LengthUnsqueeze.eq.Length.of.Gt_0.ndarray h]
  (X.unsqueeze d)[i] ≃ X[i].unsqueeze (d - 1) := by
-- proof
  intro h_length
  cases d with
  | zero =>
    contradiction
  | succ d =>
    apply GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0.ndarray (by linarith) h_i


-- created on 2025-07-12
-- updated on 2026-12-24
