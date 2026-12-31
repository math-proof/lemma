import Lemma.List.GetPermute.eq.Get.of.Gt
import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
open Tensor List


@[path]
private lemma main
  {i : Fin s.length}
-- given
  (h : i.val > 0)
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  (X.permute i d).length = s[0]'(by grind) := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0]
  ·
    apply GetPermute.eq.Get.of.Gt h
  ·
    simp
    grind

@[path]
private lemma ndarray
  {i : Fin s.length}
-- given
  (h : i.val > 0)
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  (X.permute i d).length = s[0]'(by grind) := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0.ndarray]
  ·
    apply GetPermute.eq.Get.of.Gt h
  ·
    simp
    grind


-- created on 2025-11-02
-- updated on 2026-12-13
