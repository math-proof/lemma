import Lemma.Tensor.EqMul_0'0
import Lemma.Tensor.EqMul_1
import Lemma.Tensor.GetDot.eq.Sum_MulGetS
import Lemma.Tensor.GetEye.eq.Delta
import Def.Tensor.Tensor.Nat
open Nat Tensor


@[path]
private lemma vm
  [Semiring α] [CharZero α]
-- given
  (x : Tensor α [n]) :
-- imply
  x ⬝ᵥ Tensor.eye (α := α) n = x := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro j
  apply (GetDot.eq.Sum_MulGetS.une x (Tensor.eye (α := α) n) j).trans
  apply Eq.trans
  ·
    apply Finset.sum_eq_single j
    ·
      intro k _ hk
      apply (congrArg (fun t : Tensor α [] => id (α := Tensor α []) (x[k] : Tensor α []) * id (α := Tensor α []) t) (GetEye.eq.Delta.fin (α := α) k j)).trans
      simp [hk]
      apply Tensor.EqMul_0'0.nat
    ·
      intro hj
      exact (hj (Finset.mem_univ _)).elim
  ·
    apply (congrArg (fun t : Tensor α [] => id (α := Tensor α []) (x[j] : Tensor α []) * id (α := Tensor α []) t) (GetEye.eq.Delta.fin (α := α) j j)).trans
    simp
    apply Tensor.EqMul_1.nat

@[path]
private lemma ndarray_vm
  [Semiring α] [CharZero α]
-- given
  (x : NDArray α [n]) :
-- imply
  x ⬝ᵥ NDArray.eye (α := α) n = x := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro j
  apply (GetDot.eq.Sum_MulGetS.ndarray_une x (NDArray.eye (α := α) n) j).trans
  apply Eq.trans
  ·
    apply Finset.sum_eq_single j
    ·
      intro k _ hk
      apply (congrArg (fun t : NDArray α [] => id (α := NDArray α []) (x[k] : NDArray α []) * id (α := NDArray α []) t) (GetEye.eq.Delta.ndarray (α := α) k j)).trans
      simp [hk]
      apply Tensor.EqMul_0'0.ndarray_nat
    ·
      intro hj
      exact (hj (Finset.mem_univ _)).elim
  ·
    apply (congrArg (fun t : NDArray α [] => id (α := NDArray α []) (x[j] : NDArray α []) * id (α := NDArray α []) t) (GetEye.eq.Delta.ndarray (α := α) j j)).trans
    simp
    apply Tensor.EqMul_1.ndarray_nat

@[path]
private lemma main
  [Semiring α] [CharZero α]
-- given
  (A : Tensor α [m, n]) :
-- imply
  A ⬝ᵥ Tensor.eye (α := α) n = A := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  apply Eq.of.All_EqGetS.fin
  intro j
  apply (GetDot.eq.Sum_MulGetS A (Tensor.eye (α := α) n) i j).trans
  apply Eq.trans
  ·
    apply Finset.sum_eq_single j
    ·
      intro k _ hk
      apply (congrArg (fun t : Tensor α [] => id (α := Tensor α []) A[i][k] * t) (GetEye.eq.Delta.fin (α := α) k j)).trans
      simp [hk]
      apply EqMul_0'0.nat
    ·
      intro h
      apply (h (Finset.mem_univ _)).elim
  ·
    apply (congrArg (fun t : Tensor α [] => id (α := Tensor α []) A[i][j] * t) (GetEye.eq.Delta.fin (α := α) j j)).trans
    simp
    apply EqMul_1.nat

@[path]
private lemma ndarray
  [Semiring α] [CharZero α]
-- given
  (A : NDArray α [m, n]) :
-- imply
  A ⬝ᵥ NDArray.eye (α := α) n = A := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  apply (GetDot.eq.Sum_MulGetS.ndarray A (NDArray.eye (α := α) n) i j).trans
  apply Eq.trans
  ·
    apply Finset.sum_eq_single j
    ·
      intro k _ hk
      apply (congrArg (fun t : NDArray α [] => id (α := NDArray α []) A[i][k] * t) (GetEye.eq.Delta.ndarray (α := α) k j)).trans
      simp [hk]
      apply EqMul_0'0.ndarray_nat
    ·
      intro h
      apply (h (Finset.mem_univ _)).elim
  ·
    apply (congrArg (fun t : NDArray α [] => id (α := NDArray α []) A[i][j] * t) (GetEye.eq.Delta.ndarray (α := α) j j)).trans
    simp
    apply EqMul_1.ndarray_nat


-- created on 2026-09-05
-- updated on 2026-12-29
