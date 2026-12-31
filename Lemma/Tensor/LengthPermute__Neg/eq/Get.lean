import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
open List Tensor


@[path]
private lemma main
-- given
  (X : Tensor α s)
  (d : Fin s.length) :
-- imply
  (X.permute d (-d)).length = s[d] := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0]
  ·
    rw [GetPermute__Neg.eq.Ite.of.GtLength (Nat.zero_lt_of_lt d.isLt) d d.val]
    simp
  ·
    simp
    linarith [d.isLt]

@[path]
private lemma ndarray
-- given
  (X : NDArray α s)
  (d : Fin s.length) :
-- imply
  (X.permute d (-d)).length = s[d] := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0.ndarray]
  ·
    rw [GetPermute__Neg.eq.Ite.of.GtLength (Nat.zero_lt_of_lt d.isLt) d d.val]
    simp
  ·
    simp
    linarith [d.isLt]


-- created on 2025-11-23
-- updated on 2026-12-13
