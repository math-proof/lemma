import Lemma.Tensor.LengthSum.eq.Length.of.Gt_0.GtLength
import Lemma.Tensor.Sum.as.Stack_Sum.of.GtLength
import Lemma.Tensor.SEqGetS.of.SEq.GtLength
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length)
- [fin](?lemma=Tensor.GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length.fin)
- [cast](?lemma=Tensor.GetSum.eq.Cast_SumGet.of.GtGet_0.LtAdd_1Length)
- [cast.fin](?lemma=Tensor.GetSum.eq.Cast_SumGet.of.GtGet_0.LtAdd_1Length.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Add α] [Zero α]
  {d i : ℕ}
-- given
  (h_d : d + 1 < s.length)
  (h_i : i < s[0])
  (X : Tensor α s) :
-- imply
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0]
  have : i < (X.sum (d + 1)).length := by rwa [LengthSum.eq.Length.of.Gt_0.GtLength (by linarith) (by linarith)]
  (X.sum (d + 1))[i] ≃ X[i].sum d := by
-- proof
  intro _ h_sum
  have := Length.eq.Get_0.of.GtLength_0 (by omega) X
  have he := EqGetStack.fin (fun k : Fin s[0] => X[k].sum d) ⟨i, h_i⟩
  have hs := Sum.as.Stack_Sum.of.GtLength (Nat.lt_of_succ_lt h_d) X (d := d)
  apply (congrArg (fun Z => (X.sum (d + 1)).get ⟨i, h_sum⟩ ≃ Z) he).mp
  exact SEqGetS.of.SEq.GtLength.fin h_sum hs

@[path, cast]
private lemma ndarray
  [Add α] [Zero α]
  {d i : ℕ}
-- given
  (h_d : d + 1 < s.length)
  (h_i : i < s[0])
  (X : NDArray α s) :
-- imply
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]
  have : i < (X.sum (d + 1)).length := by rwa [LengthSum.eq.Length.of.Gt_0.GtLength.ndarray (by linarith) (by linarith)]
  (X.sum (d + 1))[i] ≃ X[i].sum d := by
-- proof
  intro _ h_sum
  have := Length.eq.Get_0.of.GtLength_0.ndarray (by omega) X
  have he := EqGetStack.ndarray (fun k : Fin s[0] => X[k].sum d) ⟨i, h_i⟩
  have hs := Sum.as.Stack_Sum.of.GtLength.ndarray (Nat.lt_of_succ_lt h_d) X (d := d)
  apply (congrArg (fun Z => (X.sum (d + 1)).get ⟨i, h_sum⟩ ≃ Z) he).mp
  exact SEqGetS.of.SEq.GtLength.ndarray h_sum hs


-- created on 2025-06-24
-- updated on 2026-12-22
