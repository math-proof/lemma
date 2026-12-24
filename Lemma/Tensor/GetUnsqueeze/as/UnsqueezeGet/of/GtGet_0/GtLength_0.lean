import Lemma.Tensor.SEqGetS.of.SEq.GtLength
import Lemma.Tensor.LengthUnsqueeze.eq.Length.of.Gt_0
import Lemma.Tensor.Unsqueeze.as.Stack_Unsqueeze.of.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0)
- [fin](?lemma=Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0.fin)
- [cast](?lemma=Tensor.GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.GtLength_0)
- [cast.fin](?lemma=Tensor.GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  {i : ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0]
  have : i < (X.unsqueeze (d + 1)).length := by rwa [LengthUnsqueeze.eq.Length.of.Gt_0 (by linarith)]
  (X.unsqueeze (d + 1))[i] ≃ X[i].unsqueeze d := by
-- proof
  intro _ h_unsqueeze
  have := Length.eq.Get_0.of.GtLength_0 h_s X
  have he := EqGetStack.fin (fun k : Fin s[0] => X[k].unsqueeze d) ⟨i, h_i⟩
  have hs := Unsqueeze.as.Stack_Unsqueeze.of.GtLength_0 h_s X d
  apply (congrArg (fun Z => (X.unsqueeze (d + 1)).get ⟨i, h_unsqueeze⟩ ≃ Z) he).mp
  exact SEqGetS.of.SEq.GtLength.fin h_unsqueeze hs

@[path, cast]
private lemma ndarray
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]
  have : i < (X.unsqueeze (d + 1)).length := by rwa [LengthUnsqueeze.eq.Length.of.Gt_0.ndarray (by linarith)]
  (X.unsqueeze (d + 1))[i] ≃ X[i].unsqueeze d := by
-- proof
  intro _ h_unsqueeze
  have := Length.eq.Get_0.of.GtLength_0.ndarray h_s X
  have he := EqGetStack.ndarray (fun k : Fin s[0] => X[k].unsqueeze d) ⟨i, h_i⟩
  have hs := Unsqueeze.as.Stack_Unsqueeze.of.GtLength_0.ndarray h_s X d
  apply (congrArg (fun Z => (X.unsqueeze (d + 1)).get ⟨i, h_unsqueeze⟩ ≃ Z) he).mp
  exact SEqGetS.of.SEq.GtLength.ndarray h_unsqueeze hs


-- created on 2025-07-13
-- updated on 2026-12-23
