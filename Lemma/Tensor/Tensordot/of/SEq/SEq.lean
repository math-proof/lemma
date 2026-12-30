import Lemma.Vector.HEq.SEq
import Def.Tensor_Append.Tensor_AppendBroadcastShape.Tensor_Append
import Def.Data.Tensor.Defs
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool Vector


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
    apply HEq.SEq h_A
  .
    apply HEq.SEq h_B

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
    apply HEq.SEq h_A
  .
    apply HEq.SEq h_B


-- created on 2026-07-10
-- updated on 2026-12-14
