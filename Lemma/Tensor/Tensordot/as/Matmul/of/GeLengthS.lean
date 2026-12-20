import Lemma.Tensor.Tensordot.as.Matmul.of.GtLengthS
import Lemma.Tensor.Tensordot.eq.Matmul.of.Length
import Lemma.Tensor.SEqReshape.of.Eq
import Lemma.Tensor.SEqMatmulS.of.SEq.SEq
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Tensordot.as.Matmul.of.GeLengthS)
- [cast](?lemma=Tensor.Tensordot.eq.Cast_Matmul.of.GeLengthS)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length ≥ s'.length)
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α (s' ++ [n, k])) :
-- imply
  X.tensordot Y ≃ X.matmul (Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by simp)) (by grind) := by
-- proof
  if h : s.length = s'.length then
    rw [Tensordot.eq.Matmul.of.Length h]
    apply SEqMatmulS.of.SEq.SEq
    ·
      exact SEq.rfl X
    ·
      rw [← h]
      apply SEq_Reshape.of.Eq
      simp
  else
    apply Tensordot.as.Matmul.of.GtLengthS
    omega

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length ≥ s'.length)
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α (s' ++ [n, k])) :
-- imply
  X.tensordot Y ≃ X.matmul (Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by simp)) (by grind) := by
-- proof
  if h : s.length = s'.length then
    rw [Tensordot.eq.Matmul.of.Length.ndarray h]
    apply SEqMatmulS.of.SEq.SEq.ndarray
    ·
      exact SEq.rfl X
    ·
      rw [← h]
      apply SEq_Reshape.of.Eq.ndarray
      simp
  else
    apply Tensordot.as.Matmul.of.GtLengthS.ndarray
    omega


-- created on 2026-01-12
-- updated on 2026-12-20
