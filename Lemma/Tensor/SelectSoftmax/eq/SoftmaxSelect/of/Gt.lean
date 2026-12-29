import Lemma.Tensor.SelectDiv.eq.DivSelectS
import Lemma.Tensor.SelectExp.eq.ExpSelect
import Lemma.Tensor.SelectKeepdim.eq.KeepdimCast_Select.of.Gt
import Lemma.Tensor.SelectSum.as.SumSelect.of.Gt
import Lemma.Tensor.Softmax.eq.DivExp_KeepdimSumExp
open Bool Exp List Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.SelectSoftmax.eq.SoftmaxSelect.of.Gt)
- [comm](?lemma=Tensor.SoftmaxSelect.eq.SelectSoftmax.of.Gt)
-/
@[path, comm]
private lemma main
  [Exp α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_d : k > d)
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.softmax k).select ⟨d, by omega⟩ i = (X.select ⟨d, by omega⟩ i).softmax (k - 1) := by
-- proof
  repeat rw [Softmax.eq.DivExp_KeepdimSumExp]
  rw [SelectDiv.eq.DivSelectS]
  rw [SelectExp.eq.ExpSelect]
  apply Div.of.Eq.left
  rw [SelectKeepdim.eq.KeepdimCast_Select.of.Gt h_d]
  apply congrArg
  apply EqCast.of.SEq.Eq
  ·
    rw [EraseIdxEraseIdx.of.Gt.GtLength (by grind) h_d]
  ·
    have := SelectSum.as.SumSelect.of.Gt h_d (exp X) i
    apply this.trans
    rw [SelectExp.eq.ExpSelect]

@[path, comm]
private lemma ndarray
  [Exp α]
  {d : Fin s.length}
  {k : ℕ}
-- given
  (h_d : k > d)
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (X.softmax k).select ⟨d, by omega⟩ i = (X.select ⟨d, by omega⟩ i).softmax (k - 1) := by
-- proof
  repeat rw [Softmax.eq.DivExp_KeepdimSumExp.ndarray]
  rw [SelectDiv.eq.DivSelectS.ndarray]
  rw [SelectExp.eq.ExpSelect.ndarray]
  apply Div.of.Eq.left
  rw [SelectKeepdim.eq.KeepdimCast_Select.of.Gt.ndarray h_d]
  apply congrArg
  apply EqCast.of.SEq.Eq
  ·
    rw [EraseIdxEraseIdx.of.Gt.GtLength (by grind) h_d]
  ·
    have := SelectSum.as.SumSelect.of.Gt.ndarray h_d (exp X) i
    apply this.trans
    rw [SelectExp.eq.ExpSelect.ndarray]


-- created on 2025-11-17
-- updated on 2026-12-29
