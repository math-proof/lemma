import Lemma.Tensor.LengthSoftmax.eq.Length
import Lemma.Tensor.Softmax.as.Stack_Softmax.of.LtAdd_1Length
open Tensor Bool

@[path]
private lemma main
  [Exp α]
  {d i : ℕ}
-- given
  (h_d : d + 1 < s.length)
  (h_i : i < s[0])
  (X : Tensor α s) :
-- imply
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0]
  have : i < (X.softmax (d + 1)).length := by
    rwa [LengthSoftmax.eq.Length]
  (X.softmax (d + 1))[i] = X[i].softmax d := by
-- proof
  intro _ h_softmax
  have := Length.eq.Get_0.of.GtLength_0 (by omega) X
  have he := EqGetStack.fin (fun k : Fin s[0] => X[k].softmax d) ⟨i, h_i⟩
  have hs := Softmax.as.Stack_Softmax.of.LtAdd_1Length h_d X
  apply Eq.of.SEq
  apply (congrArg (fun Z => (X.softmax (d + 1)).get ⟨i, h_softmax⟩ ≃ Z) he).mp
  exact SEqGetS.of.SEq.GtLength.fin h_softmax hs

@[path]
private lemma ndarray
  [Exp α]
  {d i : ℕ}
-- given
  (h_d : d + 1 < s.length)
  (h_i : i < s[0])
  (X : NDArray α s) :
-- imply
  have : i < X.length := by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]
  have : i < (X.softmax (d + 1)).length := by
    rwa [LengthSoftmax.eq.Length.ndarray]
  (X.softmax (d + 1))[i] = X[i].softmax d := by
-- proof
  intro _ h_softmax
  have := Length.eq.Get_0.of.GtLength_0.ndarray (by omega) X
  have he := EqGetStack.ndarray (fun k : Fin s[0] => X[k].softmax d) ⟨i, h_i⟩
  have hs := Softmax.as.Stack_Softmax.of.LtAdd_1Length.ndarray h_d X
  apply Eq.of.SEq
  apply (congrArg (fun Z => (X.softmax (d + 1)).get ⟨i, h_softmax⟩ ≃ Z) he).mp
  exact SEqGetS.of.SEq.GtLength.ndarray h_softmax hs


-- created on 2025-11-30
-- updated on 2026-12-31
