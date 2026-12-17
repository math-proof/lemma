import Lemma.Tensor.EqGet0_0
import Def.LinearAlgebra.Matrix.Dense
open Tensor


@[path]
private lemma main
  [Zero α]
  {m n : ℕ} :
-- imply
  (0 : Tensor α [m, n]).toMatrix = 0 := by
-- proof
  ext i j
  have hz := EqGet0_0.fin (α := α) (s := [m, n]) ⟨(i : ℕ), i.isLt⟩
  have hz' := EqGet0_0.fin (α := α) (s := [n]) ⟨(j : ℕ), j.isLt⟩
  simp [Tensor.toMatrix, GetElem.getElem] at hz hz' ⊢
  rwa [hz]

@[path]
private lemma ndarray
  [Zero α]
  {m n : ℕ} :
-- imply
  (0 : NDArray α [m, n]).toMatrix = 0 := by
-- proof
  ext i j
  apply ndarray_data_injective
  funext k
  rfl


-- created on 2026-09-07
-- updated on 2026-12-15
