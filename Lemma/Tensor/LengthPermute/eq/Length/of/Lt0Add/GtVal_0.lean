import Lemma.List.GetPermute.eq.Get.of.Gt.GtAdd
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
  {i : Fin s.length}
  {d : ℤ}
-- given
  (h_i : i.val > 0)
  (h_d : 0 < i + d)
  (X : Tensor α s) :
-- imply
  (X.permute i d).length = X.length := by
-- proof
  repeat rw [Length.eq.Get_0.of.GtLength_0]
  ·
    rw [GetPermute.eq.Get.of.Gt.GtAdd h_d h_i]
  ·
    simp
    grind

@[path]
private lemma ndarray
  {i : Fin s.length}
  {d : ℤ}
-- given
  (h_i : i.val > 0)
  (h_d : 0 < i + d)
  (X : NDArray α s) :
-- imply
  (X.permute i d).length = X.length := by
-- proof
  repeat rw [Length.eq.Get_0.of.GtLength_0.ndarray]
  ·
    rw [GetPermute.eq.Get.of.Gt.GtAdd h_d h_i]
  ·
    simp
    grind


-- created on 2026-07-04
-- updated on 2026-12-13
