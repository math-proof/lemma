import Lemma.Tensor.GtSumData_0.is.GtSum_0
import Lemma.Tensor.Le.is.LeDataS
import Lemma.Vector.Lt0SumMul.of.GtSum_0.Ge_0.Gt_0
open Tensor Vector


@[path]
private lemma main
  [Semiring α] [PartialOrder α] [IsOrderedCancelAddMonoid α] [PosMulStrictMono α]
  {X Y : Tensor α [n]}
-- given
  (h_X : X > 0)
  (h_Y : Y ≥ 0)
  (h_sum : Y.sum > 0) :
-- imply
  (X * Y).sum > 0 := by
-- proof
  apply GtSum_0.of.GtSumData_0
  apply Vector.Lt0SumMul.of.GtSum_0.Ge_0.Gt_0 _ _ (GtSumData_0.of.GtSum_0 h_sum)
  · simpa [gt_iff_lt, Lt.is.LtDataS, EqData0'0] using h_X
  · simpa [ge_iff_le, Le.is.LeDataS, EqData0'0] using h_Y

@[path]
private lemma ndarray
  [Semiring α] [PartialOrder α] [IsOrderedCancelAddMonoid α] [PosMulStrictMono α]
  {X Y : NDArray α [n]}
-- given
  (h_X : X > 0)
  (h_Y : Y ≥ 0)
  (h_sum : Y.sum > 0) :
-- imply
  (X * Y).sum > 0 := by
-- proof
  have h_sum_data := (GtSumData_0.of.GtSum_0.ndarray h_sum)
  have hXdata := (Lt.is.LtDataS.ndarray 0 X).mp h_X
  have hYdata := LeDataS.of.Le.ndarray h_Y
  have hXpos : ∀ i : Fin [n].prod, 0 < X.data i := by
    intro i
    have h := hXdata i
    change 0 < X.data i at h
    exact h
  have hYnonneg : Y.data ≥ 0 := by
    intro i
    have h := hYdata i
    change 0 ≤ Y.data i at h
    exact h
  have hsumfun : Y.data.sum > 0 := by
    simpa only [Function.sum, finsum_eq_sum_of_fintype, Fin.sum_univ_def, List.sum_ofFn] using h_sum_data
  have hXY : (fun i : Fin [n].prod => X.data i * Y.data i).sum > 0 := by
    exact Vector.Lt0SumMul.of.GtSum_0.Ge_0.Gt_0.fun hXpos hYnonneg hsumfun
  apply GtSum_0.of.GtSumData_0.ndarray
  change (List.ofFn fun i : Fin [n].prod => X.data i * Y.data i).sum > 0
  simpa only [Function.sum, finsum_eq_sum_of_fintype, Fin.sum_univ_def, List.sum_ofFn] using hXY


-- created on 2026-07-29
-- updated on 2026-12-17
