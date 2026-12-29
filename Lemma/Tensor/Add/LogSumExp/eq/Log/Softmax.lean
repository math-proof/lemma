import Lemma.Tensor.Softmax.eq.TensorSoftmaxData
import Lemma.Tensor.Sum.eq.MkListSumData
import Instance.Data.Tensor.Log
import Lemma.Vector.EqLogExp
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

@[path]
private lemma ndarray
  [NeZero (n : ℕ)]
-- given
  (X : NDArray ℝ [n]) :
-- imply
  X - (log (exp X).sum : NDArray ℝ []) = log X.softmax := by
-- proof
  rw [Softmax.eq.TensorSoftmaxData.ndarray, Sum.eq.MkListSumData.ndarray, DataExp.eq.ExpData.ndarray]
  apply Eq.of.EqDataS.ndarray
  have : NeZero [n].prod := ⟨by simp [NeZero.ne n]⟩
  funext i
  have hsum_ne : Function.sum (exp X.data) ≠ 0 := (Vector.GtSumExp_0.fun X.data).ne'
  have hne : ∀ j : Fin [n].prod, exp X.data j ≠ 0 := by
    intro j
    simp [Exp.exp]
  have hdiv := congrFun
    (LogDiv.eq.SubLogS.of.All_Ne_0.Ne_0.fun (x := exp X.data) (y := Function.sum (exp X.data))
      hne hsum_ne) i
  have hlist : (List.ofFn (exp X.data)).sum = Function.sum (exp X.data) := by
    rw [List.sum_ofFn, Function.sum, finsum_eq_sum_of_fintype, Fin.sum_univ_def]
  change X.data i - Real.log ((List.ofFn (exp X.data)).sum) =
    Real.log (Function.softmax X.data i)
  rw [hlist]
  simp [Function.softmax]
  apply Eq.trans (b := log (exp X.data) i - Real.log (Function.sum (exp X.data)))
  ·
    rw [congrFun (Vector.EqLogExp.fun X.data) i]
    rfl
  ·
    exact hdiv.symm


-- created on 2022-03-31
-- updated on 2026-12-29
