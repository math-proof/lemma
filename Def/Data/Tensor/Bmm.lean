module

public import Def.Data.Tensor.Defs.Part3
public import Def.ListNat.ListNat.ListNat
public import Def.Data.Vector.Basic.Part2
public import Init.Data.List.Nat.Prod
public import Def.Tensor.Tensor_EraseIdx.Nat
public import Def.Data.Tensor.Unsqueeze
public import Def.Data.Tensor.Repeat
public import Notation.Data.Tensor.Permute
public import Batteries.Data.List.Lemmas
public import Def.Data.Nat.Nat
public import Instance.Data.Vector.Vector
public import Lemma.Nat.Eq.Eq.UFn
public import Lemma.Nat.MulMul.eq.Mul_Mul
public import Lemma.Nat.Lt_Sub.of.LtAdd
public import Lemma.Nat.LtMod.of.Gt_0
public import Lemma.Nat.Gt_0.of.Ne_0
public import Lemma.Nat.Lt.of.Prod.eq.IteGt.Ne
public import Lemma.Nat.Max.of.Prod.eq.IteGt
public import Lemma.Nat.EqMulDiv.of.Dvd
public import Lemma.Int.NegSucc.eq.NegAdd_1
public import Lemma.List.ProdInsertIdx.eq.Prod
public import Lemma.List.ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength
public import Lemma.List.EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail
public import Lemma.List.Prod.eq.Mul_ProdTail.of.GtLength_0
public import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx
public import Lemma.List.InsertIdxAppend.eq.Append_InsertIdx.of.LeLength
public import Lemma.List.SwapAppend.eq.Append_Swap.of.LeLength.LeLength
public import Lemma.List.ProdSwap.eq.Prod
public import Lemma.List.Rotate_Mod.eq.Rotate
public import Lemma.List.EqPermute
public import Lemma.List.EqTake.of.LeLength
public import Lemma.List.Drop.eq.Nil.of.LeLength
public import Lemma.List.LengthDrop.eq.SubLength
public import Lemma.List.Swap.eq.PermutePermute.of.Lt.GtLength
public import Lemma.List.Swap.of.Prod.eq.IteGt
public import Lemma.List.EqEraseIdx.of.LeLength
public import Lemma.List.Permute.eq.AppendRotateTake___Drop.of.EqVal_0
public import Lemma.List.ProdPermute.eq.MulProd_ProdAppend
public import Lemma.List.Permute__Neg.eq.AppendTake__RotateDrop.of.Val.eq.SubLength_1
public import Lemma.List.ProdPermute__Neg.eq.MulProd_ProdDrop
public import Lemma.List.ProdTake_1.eq.HeadD_1
public import Lemma.List.Rotate.eq.AppendDrop__Take
public import Def.Data.Tensor.Defs.Part2
public import Instance.Zero.Tensor
public import Instance.One.Tensor
public import Instance.NatCast.Tensor
public import Instance.NNRatCast.Tensor
public import Instance.Add.Tensor
public import Instance.HAdd.Tensor.Type.Tensor
public import Instance.HAdd.Tensor.Tensor.Tensor
public import Instance.HSub.Tensor.Type.Tensor
public import Instance.HSub.Tensor.Tensor.Tensor
public import Instance.Mul.Tensor
public import Instance.HMul.Tensor.Tensor.Tensor
public import Instance.HMul.Type.Tensor.Tensor
public import Instance.HMul.Tensor.Type.Tensor
public import Instance.Div.Tensor
public import Instance.HDiv.Tensor.Type.Tensor
public import Instance.HDiv.Tensor.Tensor.Tensor
public import Instance.Neg.Tensor
public import Instance.Inv.Tensor
public import Instance.Sub.Tensor
public import Instance.SMul.Nat.Tensor
public import Instance.SMul.Int.Tensor
public import Instance.Pow.Tensor.Nat
public import Instance.Pow.Tensor.Int
public import Instance.HAppend.Tensor_Append_Cons.Tensor_Append_Cons.Tensor_Append_ConsAdd
public import Instance.LE.Tensor
public import Instance.LT.Tensor

@[expose] public section
open List Tensor


/--
[bmm](https://docs.pytorch.org/docs/stable/generated/torch.bmm.html)
-/
def Tensor.bmm [Mul α] [Add α] [Zero α] (A : Tensor α (batch_size ++ [m, k])) (B : Tensor α (batch_size ++ [k, n])) : Tensor α (batch_size ++ [m, n]) :=
  let A : Tensor α (batch_size ++ [m, 1, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx]) (A.unsqueeze (batch_size.length + 1))
  let A : Tensor α (batch_size ++ [m, n, k]) := cast (by simp) (A.repeat ⟨batch_size.length + 1, by simp⟩ n)
  let B : Tensor α (batch_size ++ [n, k]) := cast (by simp_all [SwapAppend.eq.Append_Swap.of.LeLength.LeLength]) B.T
  let B : Tensor α (batch_size ++ [1, n, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength]) (B.unsqueeze batch_size.length)
  let B : Tensor α (batch_size ++ [m, n, k]) := cast (by simp) (B.repeat ⟨batch_size.length, by simp⟩ m)
  cast (by simp_all [EraseIdxAppend.eq.Append_EraseIdx]) ((A * B).sum (batch_size.length + 2))

/-- Same batch matmul as `Tensor.bmm`, using direct `Fin`-indexed NDArray operations. -/
def NDArray.bmm [Mul α] [Add α] [Zero α]
    (A : NDArray α (batch_size ++ [m, k])) (B : NDArray α (batch_size ++ [k, n])) :
    NDArray α (batch_size ++ [m, n]) :=
  let A : NDArray α (batch_size ++ [m, 1, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx]) (A.unsqueeze (batch_size.length + 1))
  let A : NDArray α (batch_size ++ [m, n, k]) := cast (by simp) (A.repeat ⟨batch_size.length + 1, by simp⟩ n)
  let B : NDArray α (batch_size ++ [n, k]) := cast (by simp_all [SwapAppend.eq.Append_Swap.of.LeLength.LeLength]) B.T
  let B : NDArray α (batch_size ++ [1, n, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength]) (B.unsqueeze batch_size.length)
  let B : NDArray α (batch_size ++ [m, n, k]) := cast (by simp) (B.repeat ⟨batch_size.length, by simp⟩ m)
  cast (by simp_all [EraseIdxAppend.eq.Append_EraseIdx]) ((A * B).sum (batch_size.length + 2))

