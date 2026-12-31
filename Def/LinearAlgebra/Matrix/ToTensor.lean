module

public import Mathlib.Data.Matrix.Basic
public meta import Lean
public import Instance.Data.Tensor.Tensor
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.Stack.Unexpander
public import Def.Tensor.Unexpander
public import Def.Data.Tensor.Tensor
public import Def.ListNat.ListNat.ListNat
public import Def.Tensor.Type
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
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Instance.Coe.Type.Tensor
public import Structure.Data.Tensor.Defs
public import Instance.Coe.Tensor.Tensor

@[expose] public section

/-- Rank-2 tensor whose entries are the matrix entries, row by row. -/
def Matrix.toTensor {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) : Tensor α [m, n] :=
  [i < m] [j < n] (A i j)


/-- Matrix of the entries of a rank-2 tensor. -/
def Tensor.toMatrixElem {m n : ℕ} {α : Type*} (X : Tensor α [m, n]) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun i j => (X[i, j]).item
