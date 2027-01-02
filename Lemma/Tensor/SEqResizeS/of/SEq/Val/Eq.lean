import Notation.Logic.SEq
import Def.ListNat.SimeqSize_FinProd
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Lemma.List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength
import Def.Tensor.Nat
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
import Def.Tensor.Tensor_Set.Nat.FinLength


@[path]
private lemma main
  [Zero α]
  {X : Tensor α s}
  {X' : Tensor α s'}
  {n n' : ℕ}
  {d : Fin s.length}
  {d' : Fin s'.length}
-- given
  (h_n : n = n')
  (h_d : d.val = d'.val)
  (h : X ≃ X') :
-- imply
  X.resize d n ≃ X'.resize d' n' := by
-- proof
  subst h_n
  have := h_d
  have h_s := h.left
  subst h_s
  simp [SEq] at *
  grind

@[path]
private lemma ndarray
  [Zero α]
  {X : NDArray α s}
  {X' : NDArray α s'}
  {n n' : ℕ}
  {d : Fin s.length}
  {d' : Fin s'.length}
-- given
  (h_n : n = n')
  (h_d : d.val = d'.val)
  (h : X ＝ X') :
-- imply
  (X.resize d n) ＝ (X'.resize d' n') := by
-- proof
  change SEq _ _ at h ⊢
  subst h_n
  have := h_d
  have h_s := h.left
  subst h_s
  simp [SEq] at *
  grind


-- created on 2026-07-10
-- updated on 2026-12-11
