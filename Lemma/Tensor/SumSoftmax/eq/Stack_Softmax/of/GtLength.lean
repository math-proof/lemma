import Lemma.Tensor.GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length
open Bool Tensor

@[path]
private lemma main
  [Exp α]
-- given
  (h : s.length > d)
  (f : Fin n → Tensor α s) :
-- imply
  ([k < n] f[k]).softmax (d + 1) = [k < n] f[k].softmax d := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  conv_rhs => rw [EqGetStack (fun k => f[k].softmax d) i]
  apply Eq.of.SEq
  erw [GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length (i := i) (d := d) (by simpa using Nat.succ_lt_succ h) (by simp) ([k < n] f[k])]
  simp [GetElem.getElem]
  erw [EqGetStack.fin]

@[path]
private lemma ndarray
  [Exp α]
-- given
  (h : s.length > d)
  (f : Fin n → NDArray α s) :
-- imply
  ([k : n] f[k]).softmax (d + 1) = [k : n] f[k].softmax d := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  refine Eq.trans ?_ (EqGetStack.ndarray (fun k => f[k].softmax d) i).symm
  erw [GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length.ndarray (i := i) (d := d) (by simpa using Nat.succ_lt_succ h) (by simp) ([k : n] f[k])]
  exact congrArg (fun z : NDArray α s => z.softmax d) (EqGetStack.ndarray f i)


-- created on 2025-11-30
-- updated on 2026-12-31
