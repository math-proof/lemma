import Lemma.Tensor.EqMul0_0
import Lemma.Tensor.EqMul1
import Lemma.Tensor.GetDot.eq.Sum_MulGetS
import Lemma.Tensor.GetEye.eq.Delta
import Def.Tensor.Tensor.Nat
open Nat Tensor
set_option maxHeartbeats 500000


@[path]
private lemma mv
  [Semiring α] [CharZero α]
-- given
  (x : Tensor α [n]) :
-- imply
  (Tensor.eye (α := α) n) ⬝ᵥ x = x := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro j
  apply (GetDot.eq.Sum_MulGetS.mv (Tensor.eye (α := α) n) x j).trans
  apply Eq.trans
  ·
    apply Finset.sum_eq_single j
    ·
      intro k _ hk
      apply (congrArg (fun t : Tensor α [] => id (α := Tensor α []) t * id (α := Tensor α []) (x[k] : Tensor α [])) (GetEye.eq.Delta.fin (α := α) j k)).trans
      simp [Ne.symm hk]
      apply EqMul0_0.nat
    ·
      intro hj
      exact (hj (Finset.mem_univ _)).elim
  ·
    apply (congrArg (fun t : Tensor α [] => id (α := Tensor α []) t * id (α := Tensor α []) (x[j] : Tensor α [])) (GetEye.eq.Delta.fin (α := α) j j)).trans
    simp
    apply EqMul1.nat

@[path]
private lemma ndarray_mv
  [Semiring α] [CharZero α]
-- given
  (x : NDArray α [n]) :
-- imply
  (NDArray.eye (α := α) n) ⬝ᵥ x = x := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro j
  apply (GetDot.eq.Sum_MulGetS.ndarray_mv (NDArray.eye (α := α) n) x j).trans
  apply Eq.trans
  ·
    apply Finset.sum_eq_single j
    ·
      intro k _ hk
      apply (congrArg (fun t : NDArray α [] => id (α := NDArray α []) t * id (α := NDArray α []) (x[k] : NDArray α [])) (GetEye.eq.Delta.ndarray (α := α) j k)).trans
      simp [Ne.symm hk]
      apply EqMul0_0.ndarray_nat
    ·
      intro hj
      exact (hj (Finset.mem_univ _)).elim
  ·
    apply (congrArg (fun t : NDArray α [] => id (α := NDArray α []) t * id (α := NDArray α []) (x[j] : NDArray α [])) (GetEye.eq.Delta.ndarray (α := α) j j)).trans
    simp
    apply EqMul1.ndarray_nat

@[path]
private lemma main
  [Semiring α] [CharZero α]
-- given
  (A : Tensor α [m, n]) :
-- imply
  (Tensor.eye (α := α) m) ⬝ᵥ A = A := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  apply Eq.of.All_EqGetS.fin
  intro j
  apply (GetDot.eq.Sum_MulGetS (Tensor.eye (α := α) m) A i j).trans
  apply Eq.trans
  ·
    apply Finset.sum_eq_single i
    ·
      intro k _ hk
      apply (congrArg (fun t : Tensor α [] => t * id (α := Tensor α []) A[k][j]) (GetEye.eq.Delta.fin (α := α) i k)).trans
      simp [Ne.symm hk]
      apply EqMul0_0.nat
    ·
      intro h
      apply (h (Finset.mem_univ _)).elim
  ·
    apply (congrArg (fun t : Tensor α [] => t * id (α := Tensor α []) A[i][j]) (GetEye.eq.Delta.fin (α := α) i i)).trans
    simp
    apply EqMul1.nat

@[path]
private lemma ndarray
  [Semiring α] [CharZero α]
-- given
  (A : NDArray α [m, n]) :
-- imply
  (NDArray.eye (α := α) m) ⬝ᵥ A = A := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  apply (GetDot.eq.Sum_MulGetS.ndarray (NDArray.eye (α := α) m) A i j).trans
  apply Eq.trans
  ·
    apply Finset.sum_eq_single i
    ·
      intro k _ hk
      apply (congrArg (fun t : NDArray α [] => t * id (α := NDArray α []) A[k][j]) (GetEye.eq.Delta.ndarray (α := α) i k)).trans
      simp [Ne.symm hk]
      apply EqMul0_0.ndarray_nat
    ·
      intro h
      apply (h (Finset.mem_univ _)).elim
  ·
    apply (congrArg (fun t : NDArray α [] => t * id (α := NDArray α []) A[i][j]) (GetEye.eq.Delta.ndarray (α := α) i i)).trans
    simp
    apply EqMul1.ndarray_nat


-- created on 2026-09-05
-- updated on 2026-12-29
