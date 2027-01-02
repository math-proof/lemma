import Lemma.Bool.SEq.is.Eq
import Lemma.Fin.Eq.Eq_Val
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_EraseIdx.FinGet.FinLength
import Def.Tensor.Nat
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool Fin


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
  {d : Fin s.length}
  {d' : Fin s'.length}
  {i : Fin s[d]}
  {i' : Fin s'[d']}
-- given
  (h_d : d.val = d'.val)
  (h_i : i.val = i'.val)
  (h : A ≃ B) :
-- imply
  A.select d i ≃ B.select d' i' := by
-- proof
  have h_s := h.left.symm
  have h_s := h_s.symm
  subst h_s
  rw [Eq.of.SEq h]
  have h_d := Eq.Eq_Val h_d
  subst h_d
  have h_i := Eq.Eq_Val h_i
  subst h_i
  rfl

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
  {d : Fin s.length}
  {d' : Fin s'.length}
  {i : Fin s[d]}
  {i' : Fin s'[d']}
-- given
  (h_d : d.val = d'.val)
  (h_i : i.val = i'.val)
  (h : A ＝ B) :
-- imply
  (A.select d i) ＝ (B.select d' i') := by
-- proof
  change SEq _ _ at h ⊢
  have h_s := h.left.symm
  have h_s := h_s.symm
  subst h_s
  rw [Eq.of.SEq h]
  have h_d := Eq.Eq_Val h_d
  subst h_d
  have h_i := Eq.Eq_Val h_i
  subst h_i
  rfl


-- created on 2025-11-29
-- updated on 2026-12-11
