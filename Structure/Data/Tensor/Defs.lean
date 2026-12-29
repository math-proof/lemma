module

public import Def.ListNat.Type
public import Structure.Torch.Tensor.FunctionSize
public import Structure.Tensor.FunctionFinProd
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
public section

open Bool Nat Int List Lean


/--
the concept of a Tensor is a generalization of a matrix, like the Tensor concept in pytorch / tensorflow
the declaration syntax is similar
```lean
-- in lean:
import Def.Data.Tensor.Defs
def n : ℕ := 2
def m : ℕ := 2
def l : ℕ := 2
def X : Tensor Float [n, m, l] := ⟨List.Vector.replicate (n * m * l) default⟩
#print X
```
```python
# in pytorch:
from torch import Tensor
n : int = 2
m : int = 2
l : int = 2
X = torch.Tensor(m, n, l).to(dtype=torch.float)
print(X)
```
-/
structure Tensor (α : Type _) (shape : List ℕ) where
  data : List.Vector α shape.prod
