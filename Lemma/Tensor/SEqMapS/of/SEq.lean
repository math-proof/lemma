import Lemma.Bool.SEq.is.Eq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Tensor.Nat
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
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
  (h : A ＝ B)
  (f : α → β) :
-- imply
  (A.map f) ＝ (B.map f) := by
-- proof
  change SEq _ _ at h ⊢
  have h_s : s = s' := h.left
  subst h_s
  have h := Eq.of.SEq h
  subst h
  rfl


-- created on 2026-08-08
-- updated on 2026-12-11
