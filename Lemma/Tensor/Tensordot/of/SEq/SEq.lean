import Lemma.Bool.HEq.of.SEq
import Def.LinearAlgebra.Matrix.Matmul
import Instance.HEqual.NDArray.NDArray
import Notation.Logic.HEqual
open Bool


@[path]
private lemma main
  [Mul α] [Zero α] [Add α]
  {A : Tensor α (s ++ [m, n])}
  {A' : Tensor α (s ++ [m, n'])}
  {B : Tensor α (s' ++ [n, k])}
  {B' : Tensor α (s' ++ [n', k])}
-- given
  (h_A : A ≃ A')
  (h_B : B ≃ B') :
-- imply
  A.tensordot B = A'.tensordot B' := by
-- proof
  congr 1
  .
    have h_A := h_A.left
    simp_all
  .
    apply HEq.of.SEq h_A
  .
    apply HEq.of.SEq h_B

@[path]
private lemma ndarray
  [Mul α] [Zero α] [Add α]
  {A : NDArray α (s ++ [m, n])}
  {A' : NDArray α (s ++ [m, n'])}
  {B : NDArray α (s' ++ [n, k])}
  {B' : NDArray α (s' ++ [n', k])}
-- given
  (h_A : A ＝ A')
  (h_B : B ＝ B') :
-- imply
  A.tensordot B = A'.tensordot B' := by
-- proof
  change SEq _ _ at h_A h_B
  congr 1
  .
    have h_A := h_A.left
    simp_all
  .
    apply HEq.of.SEq h_A
  .
    apply HEq.of.SEq h_B


-- created on 2026-07-10
-- updated on 2026-12-11
