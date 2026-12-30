import Lemma.Bool.SEq.is.Eq
import Def.Tensor_Append.Tensor_AppendBroadcastShape.EqLengthS.Tensor_Append
import Def.Data.Tensor.Defs
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool


@[path]
private lemma main
  [Mul α] [Zero α] [Add α]
  {A : Tensor α (s_A ++ [m, t])}
  {A' : Tensor α (s_A' ++ [m, t])}
  {B : Tensor α (s_B ++ [t, k])}
  {B' : Tensor α (s_B' ++ [t, k])}
-- given
  (h : s_A.length = s_B.length)
  (h_A : A ≃ A')
  (h_B : B ≃ B') :
-- imply
  have h_A' : s_A = s_A' := by
    have := h_A.left
    simp at this
    assumption
  have h_B' : s_B = s_B' := by
    have := h_B.left
    simp at this
    assumption
  A.matmul B h ≃ A'.matmul B' (by grind) := by
-- proof
  intro h_A' h_B'
  have h_A' := h_A'
  have h_B' := h_B'
  subst h_A' h_B'
  have h_A := Eq.of.SEq h_A
  have h_B := Eq.of.SEq h_B
  subst h_A h_B
  rfl

@[path]
private lemma ndarray
  [Mul α] [Zero α] [Add α]
  {A : NDArray α (s_A ++ [m, t])}
  {A' : NDArray α (s_A' ++ [m, t])}
  {B : NDArray α (s_B ++ [t, k])}
  {B' : NDArray α (s_B' ++ [t, k])}
-- given
  (h : s_A.length = s_B.length)
  (h_A : A ＝ A')
  (h_B : B ＝ B') :
-- imply
  have h_A' : s_A = s_A' := by
    have := h_A.left
    simp at this
    assumption
  have h_B' : s_B = s_B' := by
    have := h_B.left
    simp at this
    assumption
  (A.matmul B h) ＝ (A'.matmul B' (by grind)) := by
-- proof
  intro h_A' h_B'
  change SEq _ _ at h_A h_B ⊢
  have h_A' := h_A'
  have h_B' := h_B'
  subst h_A' h_B'
  have h_A := Eq.of.SEq h_A
  have h_B := Eq.of.SEq h_B
  subst h_A h_B
  rfl


-- created on 2026-01-11
-- updated on 2026-12-11
