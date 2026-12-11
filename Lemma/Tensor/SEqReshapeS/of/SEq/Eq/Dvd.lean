import Lemma.Bool.SEq.is.Eq
import Def.Data.Tensor.Reshape
open Bool


@[path]
private lemma main
  [Mul α] [Zero α] [Add α]
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_dvd : s.prod ∣ s_A.prod)
  (h_s : s_A = s_B)
  (h : A ≃ B) :
-- imply
  A.reshape s_A h_dvd ≃ B.reshape s_B (by rwa [← h_s, ← h.left]) := by
-- proof
  subst h_s
  have h_s' := h.left
  subst h_s'
  have h := Eq.of.SEq h
  subst h
  rfl

@[path]
private lemma ndarray
  [Mul α] [Zero α] [Add α]
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_dvd : s.prod ∣ s_A.prod)
  (h_s : s_A = s_B)
  (h : SEq (Vector := fun shape => NDArray α shape) A B) :
-- imply
  SEq (Vector := fun shape => NDArray α shape)
    (A.reshape s_A h_dvd) (B.reshape s_B (by rwa [← h_s, ← h.left])) := by
-- proof
  subst h_s
  have h_s' := h.left
  subst h_s'
  have h := Eq.of.SEq h
  subst h
  rfl


-- created on 2026-01-12
-- updated on 2026-12-11
