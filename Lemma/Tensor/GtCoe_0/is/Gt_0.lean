import Lemma.Hyperreal.GtCoe_0.is.Gt_0
import Lemma.Tensor.Lt0Map.of.Gt_0.All_GtUFn_0
import Lemma.Vector.GetMap.eq.UFnGet
import Instance.Analysis.Real.Relational
import Batteries.Data.List.Lemmas
import Def.Data.Nat.Nat
import Instance.Data.Vector.Vector
import Lemma.Nat.Eq.Eq.UFn
import Lemma.Nat.MulMul.eq.Mul_Mul
import Lemma.Nat.Lt_Sub.of.LtAdd
import Lemma.Nat.LtMod.of.Gt_0
import Lemma.Nat.Gt_0.of.Ne_0
import Lemma.Nat.Lt.of.Prod.eq.IteGt.Ne
import Lemma.Nat.Max.of.Prod.eq.IteGt
import Lemma.Nat.EqMulDiv.of.Dvd
import Lemma.Int.NegSucc.eq.NegAdd_1
import Lemma.List.ProdInsertIdx.eq.Prod
import Lemma.List.ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength
import Lemma.List.EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail
import Lemma.List.Prod.eq.Mul_ProdTail.of.GtLength_0
import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx
import Lemma.List.InsertIdxAppend.eq.Append_InsertIdx.of.LeLength
import Lemma.List.SwapAppend.eq.Append_Swap.of.LeLength.LeLength
import Lemma.List.ProdSwap.eq.Prod
import Lemma.List.Rotate_Mod.eq.Rotate
import Lemma.List.EqPermute
import Lemma.List.EqTake.of.LeLength
import Lemma.List.EqDrop.LeLength
import Lemma.List.LengthDrop.eq.SubLength
import Lemma.List.Swap.eq.PermutePermute.of.Lt.GtLength
import Lemma.List.Swap.of.Prod.eq.IteGt
import Lemma.List.EqEraseIdx.LeLength
import Lemma.List.Permute.eq.AppendRotateTake___Drop.of.EqVal_0
import Lemma.List.ProdPermute.eq.MulProd_ProdAppend
import Lemma.List.Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1
import Lemma.List.ProdPermute__Neg.eq.MulProd_ProdDrop
import Lemma.List.ProdTake_1.eq.HeadD_1
import Lemma.List.Rotate.eq.AppendDrop__Take
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Instance.Coe.Type.Tensor
import Structure.Data.Tensor.Defs
import Instance.Coe.Tensor.Tensor
open Hyperreal Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.GtCoe_0.is.Gt_0)
- [comm](?lemma=Tensor.Gt_0.is.GtCoe_0)
- [mp](?lemma=Tensor.Gt_0.of.GtCoe_0)
- [mpr](?lemma=Tensor.GtCoe_0.of.Gt_0)
-/
@[path, comm, mp, mpr]
private lemma main
  {X : Tensor ℝ s} :
-- imply
  (X : Tensor ℝ* s) > 0 ↔ X > 0 := by
-- proof
  constructor
  ·
    intro h
    rw [gt_iff_lt, Lt.is.LtDataS, EqData0'0, Lt.is.All_Lt] at h ⊢
    intro i
    have hi := h i
    simp [GetElem.getElem, EqGet0_0.fin] at hi ⊢
    rw [← MapData.eq.DataMap] at hi
    rw [GetMap.eq.UFnGet.fin] at hi
    exact Gt_0.of.GtCoe_0 hi
  ·
    intro h
    apply Lt0Map.of.Gt_0.All_GtUFn_0 _ h
    intro a ha
    exact GtCoe_0.of.Gt_0 ha

@[path, comm, mp, mpr]
private lemma ndarray
  {X : NDArray ℝ s} :
-- imply
  (X : NDArray ℝ* s) > 0 ↔ X > 0 := by
-- proof
  rw [gt_iff_lt, gt_iff_lt]
  rw [Lt.is.LtDataS.ndarray, Lt.is.LtDataS.ndarray]
  change (0 : Fin s.prod → ℝ*) < (fun i => (X.data i : ℝ*)) ↔
    (0 : Fin s.prod → ℝ) < X.data
  constructor
  ·
    intro h i
    exact Gt_0.of.GtCoe_0 (h i)
  ·
    intro h i
    exact GtCoe_0.of.Gt_0 (h i)


-- created on 2026-08-16
-- updated on 2026-12-15
