import Lemma.Bool.SEq.is.Eq
import Instance.LinearAlgebra.Matrix.Matmul
import Def.Data.Tensor.Defs
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
  {A : Tensor α s_A}
  {B : Tensor α s_B}
-- given
  (h : A ≃ B)
  (X : Tensor α s_X) :
-- imply
  A ⬝ᵥ X ≃ B ⬝ᵥ X := by
-- proof
  have h_s := h.left
  subst h_s
  have h := Eq.of.SEq h
  subst h
  rfl

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {A : NDArray α s_A}
  {B : NDArray α s_B}
-- given
  (h : A ＝ B)
  (X : NDArray α s_X) :
-- imply
  (A ⬝ᵥ X) ＝ (B ⬝ᵥ X) := by
-- proof
  change SEq _ _ at h ⊢
  have h_s := h.left
  subst h_s
  have h := Eq.of.SEq h
  subst h
  rfl

@[path]
private lemma left
  [Mul α] [Add α] [Zero α]
  {A : Tensor α s_A}
  {B : Tensor α s_B}
-- given
  (h : A ≃ B)
  (X : Tensor α s_X) :
-- imply
  X ⬝ᵥ A ≃ X ⬝ᵥ B := by
-- proof
  have h_s := h.left
  subst h_s
  have h := Eq.of.SEq h
  subst h
  rfl

@[path]
private lemma ndarray_left
  [Mul α] [Add α] [Zero α]
  {A : NDArray α s_A}
  {B : NDArray α s_B}
-- given
  (h : A ＝ B)
  (X : NDArray α s_X) :
-- imply
  (X ⬝ᵥ A) ＝ (X ⬝ᵥ B) := by
-- proof
  change SEq _ _ at h ⊢
  have h_s := h.left
  subst h_s
  have h := Eq.of.SEq h
  subst h
  rfl


-- created on 2026-01-13
-- updated on 2026-12-11
