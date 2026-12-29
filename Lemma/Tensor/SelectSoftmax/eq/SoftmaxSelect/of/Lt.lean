import Lemma.Tensor.SelectDiv.eq.DivSelectS
import Lemma.Tensor.SelectExp.eq.ExpSelect
import Lemma.Tensor.SelectKeepdim.eq.KeepdimCast_Select.of.Lt
import Lemma.Tensor.SelectSum.as.SumSelect.of.Lt
import Lemma.Tensor.Softmax.eq.DivExp_KeepdimSumExp
open Bool Exp List Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.SelectSoftmax.eq.SoftmaxSelect.of.Lt)
- [comm](?lemma=Tensor.SoftmaxSelect.eq.SelectSoftmax.of.Lt)
-/
@[path, comm]
private lemma main
  [Exp α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k < d)
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.softmax k).select d i = (X.select d i).softmax k := by
-- proof
  repeat rw [Softmax.eq.DivExp_KeepdimSumExp]
  rw [SelectDiv.eq.DivSelectS]
  rw [SelectExp.eq.ExpSelect]
  apply Div.of.Eq.left
  rw [SelectKeepdim.eq.KeepdimCast_Select.of.Lt h_k]
  apply congrArg
  apply EqCast.of.SEq.Eq
  ·
    conv_rhs => rw [EraseIdxEraseIdx.of.Gt.GtLength (by grind) h_k]
  ·
    have := SelectSum.as.SumSelect.of.Lt h_k (exp X) i
    apply this.trans
    rw [SelectExp.eq.ExpSelect]

@[path, comm]
private lemma ndarray
  [Exp α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_k : k < d)
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (X.softmax k).select d i = (X.select d i).softmax k := by
-- proof
  repeat rw [Softmax.eq.DivExp_KeepdimSumExp.ndarray]
  rw [SelectDiv.eq.DivSelectS.ndarray]
  rw [SelectExp.eq.ExpSelect.ndarray]
  apply Div.of.Eq.left
  rw [SelectKeepdim.eq.KeepdimCast_Select.of.Lt.ndarray h_k]
  apply congrArg
  apply EqCast.of.SEq.Eq
  ·
    conv_rhs => rw [EraseIdxEraseIdx.of.Gt.GtLength (by grind) h_k]
  ·
    have := SelectSum.as.SumSelect.of.Lt.ndarray h_k (exp X) i
    apply this.trans
    rw [SelectExp.eq.ExpSelect.ndarray]


-- created on 2025-11-17
-- updated on 2026-12-29
