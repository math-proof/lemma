import Lemma.Tensor.Dot.eq.SumMul__0
import Lemma.Tensor.GetMul.eq.MulGetS
import Lemma.Tensor.Mul
import Lemma.Tensor.Sum_0.eq.Sum_Get
open Fin Tensor Vector


@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A B : Tensor α [n]) :
-- imply
  A ⬝ᵥ B = ∑ k : Fin n, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k] := by
-- proof
  apply (Dot.eq.SumMul__0 A B).trans
  apply (Sum_0.eq.Sum_Get (A * B)).trans
  apply Finset.sum_congr rfl
  intro k _
  apply (GetMul.eq.MulGetS A B k).trans
  exact (Tensor.Mul (A[k] : Tensor α []) (B[k] : Tensor α [])).symm

@[path]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (A B : NDArray α [n]) :
-- imply
  A ⬝ᵥ B = ∑ k : Fin n, id (α := NDArray α []) A[k] * id (α := NDArray α []) B[k] := by
-- proof
  apply (Dot.eq.SumMul__0.ndarray A B).trans
  apply (Sum_0.eq.Sum_Get.ndarray (A * B)).trans
  apply Finset.sum_congr rfl
  intro k _
  apply (GetMul.eq.MulGetS.ndarray A B k).trans
  exact (Tensor.Mul.ndarray (A[k] : NDArray α []) (B[k] : NDArray α [])).symm


-- created on 2019-11-09
-- updated on 2026-12-24
