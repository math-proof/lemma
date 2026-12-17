import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.GtSumData_0.is.GtSum_0
import Lemma.Vector.GtSumExp_0
open Exp Tensor Vector


@[path]
private lemma main
  [ExpPos α]
  [IsOrderedCancelAddMonoid α]
  {X : Tensor α [n]}
-- given
  (h : n ≠ 0) :
-- imply
  (exp X).sum > 0 := by
-- proof
  have : NeZero n := ⟨h⟩
  have : NeZero [n].prod := ⟨by simpa using h⟩
  apply GtSum_0.of.GtSumData_0
  rw [DataExp.eq.ExpData]
  apply Vector.GtSumExp_0

@[path]
private lemma ndarray
  [ExpPos α]
  [IsOrderedCancelAddMonoid α]
  {X : NDArray α [n]}
-- given
  (h : n ≠ 0) :
-- imply
  (exp X).sum > 0 := by
-- proof
  have : NeZero n := ⟨h⟩
  have : NeZero [n].prod := ⟨by simpa using h⟩
  apply GtSum_0.of.GtSumData_0.ndarray (X := exp X)
  rw [DataExp.eq.ExpData.ndarray]
  have hpos := Vector.GtSumExp_0.fun X.data
  simpa only [Function.sum, finsum_eq_sum_of_fintype, Fin.sum_univ_def, List.sum_ofFn] using hpos


-- created on 2026-08-16
-- updated on 2026-12-17
