import Lemma.Tensor.SEqMatmulS.of.SEq.SEq
open Tensor


@[path]
private lemma main
  [Mul α] [Zero α] [Add α]
  {A : Tensor α (s_A ++ [m, t])}
  {A' : Tensor α (s_A' ++ [m', t])}
  {B : Tensor α (s_B ++ [t, k])}
  {B' : Tensor α (s_B' ++ [t, k'])}
-- given
  (h_m : m = m')
  (h_k : k = k')
  (h : s_A.length = s_B.length)
  (h_A : A ≃ A')
  (h_B : B ≃ B') :
-- imply
  have : s_A = s_A' := by
    have := h_A.left
    simp [h_m] at this
    assumption
  have : s_B = s_B' := by
    have := h_B.left
    simp [h_k] at this
    assumption
  A.matmul B (by grind) ≃ A'.matmul B' (by grind) := by
-- proof
  subst h_m h_k
  apply SEqMatmulS.of.SEq.SEq h h_A h_B

@[path]
private lemma ndarray
  [Mul α] [Zero α] [Add α]
  {A : NDArray α (s_A ++ [m, t])}
  {A' : NDArray α (s_A' ++ [m', t])}
  {B : NDArray α (s_B ++ [t, k])}
  {B' : NDArray α (s_B' ++ [t, k'])}
-- given
  (h_m : m = m')
  (h_k : k = k')
  (h : s_A.length = s_B.length)
  (h_A : A ＝ A')
  (h_B : B ＝ B') :
-- imply
  have : s_A = s_A' := by
    have := h_A.left
    simp [h_m] at this
    assumption
  have : s_B = s_B' := by
    have := h_B.left
    simp [h_k] at this
    assumption
  A.matmul B (by grind) ＝ A'.matmul B' (by grind) := by
-- proof
  subst h_m h_k
  apply SEqMatmulS.of.SEq.SEq.ndarray h h_A h_B


-- created on 2026-01-12
-- updated on 2026-12-14
