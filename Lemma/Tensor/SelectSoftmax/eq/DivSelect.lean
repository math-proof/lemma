import Lemma.Tensor.SelectDiv.eq.DivSelectS
import Lemma.Tensor.Softmax.eq.DivExp_KeepdimSumExp
import Lemma.Tensor.Sum.eq.SelectKeepdimSum
open Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.SelectSoftmax.eq.DivSelect)
- [comm](?lemma=Tensor.DivSelect.eq.SelectSoftmax)
-/
@[path, comm]
private lemma main
  [Exp α]
  {d : Fin s.length}
-- given
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.softmax d).select d i = (Exp.exp X).select d i / (Exp.exp X).sum d := by
-- proof
  rw [Softmax.eq.DivExp_KeepdimSumExp]
  rw [SelectDiv.eq.DivSelectS]
  apply Div.of.Eq.left
  apply SelectKeepdimSum.eq.Sum

@[path, comm]
private lemma ndarray
  [Exp α]
  {d : Fin s.length}
-- given
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (X.softmax d).select d i = (Exp.exp X).select d i / (Exp.exp X).sum d := by
-- proof
  rw [Softmax.eq.DivExp_KeepdimSumExp.ndarray]
  rw [SelectDiv.eq.DivSelectS.ndarray]
  apply Div.of.Eq.left
  apply SelectKeepdimSum.eq.Sum.ndarray


-- created on 2025-11-17
-- updated on 2026-12-25
