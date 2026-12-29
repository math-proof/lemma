import Instance.LinearAlgebra.Matrix.Matmul
import Instance.Data.Vector.Basic.Dot
open Tensor Nat


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s ≠ [])
  (h_len : s'.length ≤ s.length)
  (X : Tensor α (n :: s))
  (Y : Tensor α (n' :: s'))
  (i : Fin n) :
-- imply
  i < (X ⬝ᵥ Y).length := by
-- proof
  if h_s' : s'.length > 0 then
    obtain h_len | h_len := Lt.ou.Eq.of.Le h_len
    ·
      rw [Length.eq.Get_0.of.GtLength_0] <;>
      ·
        simp [List.matmul_shape, List.broadcast_shape]
        grind
    ·
      by_cases h_n : n' < n <;>
      ·
        rw [Length.eq.Get_0.of.GtLength_0] <;>
        ·
          simp [List.matmul_shape, List.broadcast_shape]
          grind
  else
    rw [Length.eq.Get_0.of.GtLength_0] <;>
    ·
      simp [List.matmul_shape, List.broadcast_shape]
      grind

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s ≠ [])
  (h_len : s'.length ≤ s.length)
  (X : NDArray α (n :: s))
  (Y : NDArray α (n' :: s'))
  (i : Fin n) :
-- imply
  i < (X ⬝ᵥ Y).length := by
-- proof
  let Xt : Tensor α (n :: s) := ⟨List.Vector.ofFn X.data⟩
  let Yt : Tensor α (n' :: s') := ⟨List.Vector.ofFn Y.data⟩
  have h := main h_s h_len Xt Yt i
  change i < (NDArray.einsum X Y).length
  change i < (Tensor.einsum Xt Yt).length at h
  have hlen (t : List ℕ) (A : Tensor α t) (B : NDArray α t) : A.length = B.length := by
    cases t <;> rfl
  rwa [hlen _ (Xt.einsum Yt) (X.einsum Y)] at h


-- created on 2026-01-04
-- updated on 2026-12-08
