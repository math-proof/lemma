module
public import Def.Tensor.Nat
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Data.List.List.Basic
public import Lemma.List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength
public import Def.Tensor.ListNat
public import Def.Data.Vector.Basic.Part2
public import Init.Data.List.Nat.Prod
public import Def.Tensor.Tensor_EraseIdx.Nat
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
public import Instance.LE.Tensor
public import Instance.LT.Tensor
public import Def.Tensor_Append.Tensor_Append.Tensor_Append
public import Def.ListNat.SimeqSize_FinProd
public import Def.Tensor.Tensor.DvdProdS.ListNat
public import Def.Data.Tensor.Unsqueeze
public import Def.Tensor.Tensor_Set.Nat.FinLength
public import Notation.Data.Tensor.Permute
public import Def.Tensor.Type
public import Def.Tensor_Cons_Cons.Tensor_Cons_ConsAdd.Tensor_Cons_Cons
public import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
public import Def.Tensor_Cons.Tensor_ConsAdd.Tensor_Cons
public import Def.Slice.FunFinS.Nat
public import Lemma.Nat.Le_Sub_1.of.Lt
public import Lemma.Nat.LtAddS.is.Lt
public import Lemma.Nat.MulMul.eq.Mul_Mul
public import Lemma.List.HeadD.eq.Get_0.GtLength_0
public import Lemma.List.EqConsGet_0Tail.GtLength_0
public import Lemma.Tensor.GtLength_0.of.GtLength_0
public import Def.Tensor.Tensor_Drop_Length.In_CartesianProductTake_Length.ListNat
public import Def.Tensor.Tensor_AppendMapEnumerate_Fun_LengthIndex_Drop_Length.ListSlice
public import Def.Tensor.Tensor_Tail.FinLength
public import Instance.Coe.Tensor.Matrix_Fin
@[expose] public section


/-- View a rank-three array as a batch of matrices indexed by its first axis. -/
instance {α : Type*} {b m n : ℕ} :
  Coe (NDArray α [b, m, n]) (Fin b → Matrix (Fin m) (Fin n) α) where
  coe X i := Matrix.of fun j k => (((X.get i).get j).get k).item

/-- View a rank-three tensor as a batch of matrices indexed by its first axis. -/
instance instCoeTorchTensorBatchMatrix {α : Type _} {b m n : Nat} :
    Coe (Torch.Tensor α [b, m, n]) (Fin b → Matrix (Fin m) (Fin n) α) where
  coe X i := Matrix.of fun j k => (((X.get i).get j).get k).item
