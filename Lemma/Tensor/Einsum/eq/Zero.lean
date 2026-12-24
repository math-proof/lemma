import Lemma.Tensor.Einsum.eq.SumMulDataS
open Tensor Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X Y : Tensor α [0]) :
-- imply
  X.einsum Y = 0 := by
-- proof
  simp [Einsum.eq.SumMulDataS]
  apply Eq.of.EqDataS
  simp [Tensor.sum, EqData0'0]
  apply Eq.of.All_EqGetS.fin
  intro i
  rw [Vector.GetCast.eq.Get.of.Eq.fin (by simp)]
  erw [Vector.EqGet0_0.fin]

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X Y : NDArray α [0]) :
-- imply
  X.einsum Y = 0 := by
-- proof
  rw [Einsum.eq.SumMulDataS.ndarray]
  apply congrArg NDArray.mk
  funext i
  fin_cases i
  simp
  rw [NDArray.sum.go.eq_1]


-- created on 2026-07-06
-- updated on 2026-12-24
