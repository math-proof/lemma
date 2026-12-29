import Instance.LinearAlgebra.Matrix.Matmul
import Instance.Data.Vector.Basic.Dot
open Tensor Nat


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ s'.length)
  (X : Tensor α (n :: (s ++ [k])))
  (Y : Tensor α (s' ++ [n', k']))
  (i : Fin n) :
-- imply
  i < (X ⬝ᵥ Y).length := by
-- proof
  match s, s' with
  | [], []
  | _ :: _, [] =>
    rw [Length.eq.Get_0.of.GtLength_0 (by simp [List.matmul_shape])]
    simp [List.matmul_shape, List.broadcast_shape]
  | sₐ :: sₜ, s'ₐ :: s'ₜ =>
    rw [Length.eq.Get_0.of.GtLength_0 (by simp [List.matmul_shape, List.broadcast_shape])]
    simp [List.matmul_shape, List.broadcast_shape]
    grind

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ s'.length)
  (X : NDArray α (n :: (s ++ [k])))
  (Y : NDArray α (s' ++ [n', k']))
  (i : Fin n) :
-- imply
  i < (X ⬝ᵥ Y).length := by
-- proof
  let Xt : Tensor α (n :: (s ++ [k])) := ⟨List.Vector.ofFn X.data⟩
  let Yt : Tensor α (s' ++ [n', k']) := ⟨List.Vector.ofFn Y.data⟩
  have h := main h_s Xt Yt i
  change i < (NDArray.einsum X Y).length
  change i < (Tensor.einsum Xt Yt).length at h
  have hlen (t : List ℕ) (A : Tensor α t) (B : NDArray α t) : A.length = B.length := by
    cases t <;> rfl
  rwa [hlen _ (Xt.einsum Yt) (X.einsum Y)] at h


-- created on 2026-07-16
-- updated on 2026-12-08
