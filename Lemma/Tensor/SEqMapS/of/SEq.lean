import Lemma.Bool.SEq.is.Eq
import Def.Data.Tensor.Defs.Part3
open Bool


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (f : α → β) :
-- imply
  A.map f ≃ B.map f := by
-- proof
  have h_s : s = s' := h.left
  subst h_s
  have h := Eq.of.SEq h
  subst h
  rfl

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : SEq (Vector := fun shape => NDArray α shape) A B)
  (f : α → β) :
-- imply
  SEq (Vector := fun shape => NDArray β shape) (A.map f) (B.map f) := by
-- proof
  have h_s : s = s' := h.left
  subst h_s
  have h := Eq.of.SEq h
  subst h
  rfl


-- created on 2026-08-08
-- updated on 2026-12-11
