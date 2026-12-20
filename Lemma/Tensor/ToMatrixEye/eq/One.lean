import Lemma.Nat.Delta.eq.Ite
import Lemma.Tensor.GetEye.eq.Delta
import Def.LinearAlgebra.Matrix.Dense
open Nat Tensor


@[path]
private lemma main
  [AddMonoidWithOne α] [CharZero α] :
-- imply
  (Tensor.eye (α := α) n).toMatrix = 1 := by
-- proof
  ext i j
  apply Eq.trans (GetEye.eq.Delta.fin (α := α) i j)
  simp only [Matrix.one_apply]
  rw [Delta.eq.Ite]
  if hij : i = j then
    simp [hij]
    apply cast_one
  else
    simp [hij]
    apply cast_zero

@[path]
private lemma ndarray
  [AddMonoidWithOne α] [CharZero α] :
-- imply
  (NDArray.eye (α := α) n).toMatrix = 1 := by
-- proof
  ext i j
  have h : NDArray.toMatrix (NDArray.eye (α := α) n) i j = (NDArray.eye (α := α) n)[i, j] := by
    apply ndarray_data_injective
    funext k
    fin_cases k
    simp only [NDArray.toMatrix, GetElem.getElem, NDArray.get, NDArray.eye]
    congr 2
    all_goals apply Fin.ext
    all_goals simp [List.prod_cons]
  rw [h]
  apply Eq.trans (GetEye.eq.Delta.ndarray (α := α) i j)
  simp only [Matrix.one_apply]
  rw [Delta.eq.Ite]
  if hij : i = j then
    simp [hij]
    apply ndarray_data_injective
    funext k
    fin_cases k
    change (↑(1 : ℕ) : α) = (1 : α)
    exact Nat.cast_one
  else
    simp [hij]
    apply ndarray_data_injective
    funext k
    fin_cases k
    change (↑(0 : ℕ) : α) = (0 : α)
    exact Nat.cast_zero


-- created on 2026-09-05
-- updated on 2026-12-20
