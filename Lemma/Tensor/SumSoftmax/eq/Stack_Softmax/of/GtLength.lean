import Lemma.Tensor.GetSoftmax.eq.SoftmaxGet.of.GtGet_0.LtAdd_1Length
import Lean
import Instance.Data.Tensor.Tensor
import Def.Data.Tensor.Defs.Part3
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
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


-- created on 2025-11-30
-- updated on 2026-12-27
