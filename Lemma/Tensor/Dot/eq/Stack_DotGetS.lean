import Lemma.Tensor.GetDot.eq.DotGetS
open Tensor
set_option maxHeartbeats 1000000


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, l])
  (B : Tensor α [l, n]) :
-- imply
  A ⬝ᵥ B = [i < m] [j < n] A[i] ⬝ᵥ Bᵀ[j] := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro (i : Fin m)
  apply Eq.of.All_EqGetS.fin
  intro (j : Fin n)
  have : ([i < m] [j < n] A[i] ⬝ᵥ Bᵀ[j])[i][j] = A[i] ⬝ᵥ Bᵀ[j] := by
    erw [EqGetStack (fun a : Fin m => [b < n] A[a] ⬝ᵥ Bᵀ[b]) i]
    erw [EqGetStack (fun b : Fin n => A[i] ⬝ᵥ Bᵀ[b]) j]
  exact (GetDot.eq.DotGetS.fin A B i j).trans this.symm

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, l])
  (B : NDArray α [l, n]) :
-- imply
  A ⬝ᵥ B = [i : m] [j : n] A[i] ⬝ᵥ B.T[j] := by
-- proof
  apply Eq.of.All_EqGetS.ndarray (m := m) (s := [n])
  intro (i : Fin m)
  apply Eq.of.All_EqGetS.ndarray (m := n) (s := [])
  intro (j : Fin n)
  have : ([a : m] [b : n] A[a] ⬝ᵥ B.T[b])[i][j] = A[i] ⬝ᵥ B.T[j] := by
    erw [EqGetStack.ndarray (fun a : Fin m => [b : n] A[a] ⬝ᵥ B.T[b]) i]
    erw [EqGetStack.ndarray (fun b : Fin n => A[i] ⬝ᵥ B.T[b]) j]
    rfl
  exact (GetDot.eq.DotGetS.ndarray A B i j).trans this.symm


-- created on 2025-07-19
-- updated on 2026-12-27
