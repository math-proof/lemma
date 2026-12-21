import Lemma.Tensor.Softmax.eq.TensorSoftmaxData
import Lemma.Tensor.Sum.eq.MkListSumData
import Lemma.Tensor.EqLogExp
import Lemma.Vector.LogDiv.eq.SubLogS.of.All_Ne_0.Ne_0
import Lemma.Vector.GtSumExp_0
open Exp Log Tensor Vector


@[path]
private lemma main
  [NeZero (n : ℕ)]
-- given
  (X : Tensor ℝ [n]) :
-- imply
  X - (log (exp X).sum : Tensor ℝ []) = log X.softmax := by
-- proof
  rw [Softmax.eq.TensorSoftmaxData, Sum.eq.MkListSumData, DataExp.eq.ExpData]
  apply Eq.of.EqDataS
  change X.data - log (exp X.data).sum = log (exp X.data / (exp X.data).sum)
  have : NeZero [n].prod := ⟨by simp [NeZero.ne n]⟩
  rw [LogDiv.eq.SubLogS.of.All_Ne_0.Ne_0 _ (Vector.GtSumExp_0 X.data).ne', Vector.EqLogExp]
  intro i
  rw [GetExp.eq.ExpGet]
  exact (Real.exp_pos _).ne'


-- created on 2022-03-31
-- updated on 2026-12-21
