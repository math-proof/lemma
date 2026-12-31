module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Data.Vector.Basic.Part2
public import Init.Data.List.Nat.Prod
public import Def.Tensor.Tensor_EraseIdx.Nat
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
public import Lemma.List.EqDrop.LeLength
public import Lemma.List.LengthDrop.eq.SubLength
public import Lemma.List.Swap.eq.PermutePermute.of.Lt.GtLength
public import Lemma.List.Swap.of.Prod.eq.IteGt
public import Lemma.List.EqEraseIdx.LeLength
public import Lemma.List.Permute.eq.AppendRotateTake___Drop.of.EqVal_0
public import Lemma.List.ProdPermute.eq.MulProd_ProdAppend
public import Lemma.List.Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1
public import Lemma.List.ProdPermute__Neg.eq.MulProd_ProdDrop
public import Lemma.List.ProdTake_1.eq.HeadD_1
public import Lemma.List.Rotate.eq.AppendDrop__Take
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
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
open Tensor


/--
[torch.mean](https://docs.pytorch.org/docs/stable/generated/torch.mean.html)

Compute the mean of a tensor along a given dimension.
use (X.mean dim).keepdim to keep the dimension
-/
def Tensor.mean [Add α] [Zero α] [Div α] [NatCast α] (X : Tensor α s) (dim : ℕ := s.length - 1) : Tensor α (s.eraseIdx dim) :=
  let size := if h_dim : dim < s.length then s.get ⟨dim, h_dim⟩ else 1
  X.sum dim / (size : α)

/--
[torch.mean](https://docs.pytorch.org/docs/stable/generated/torch.mean.html)

Compute the mean of an `NDArray` along a given dimension.
use (X.mean dim).keepdim to keep the dimension
-/
def NDArray.mean [Add α] [Zero α] [Div α] [NatCast α] (X : NDArray α s) (dim : ℕ := s.length - 1) : NDArray α (s.eraseIdx dim) :=
  let size := if h_dim : dim < s.length then s.get ⟨dim, h_dim⟩ else 1
  X.sum dim / (size : α)

