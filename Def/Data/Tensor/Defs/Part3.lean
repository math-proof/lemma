module

public import Batteries.Data.List.Lemmas
public import Def.Data.Nat.Nat
public import Structure.Data.Tensor.Defs
public import Def.Data.Vector.Basic
public import Lemma.Bool.UFn.of.Eq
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

@[expose] public section
open Bool Nat Int List Lean


def Tensor.OfVector (X : List.Vector (Tensor α s) n) : Tensor α (n :: s) :=
  ⟨(X.map Tensor.data).flatten⟩

def NDArray.OfVector (X : Fin n → NDArray α s) : NDArray α (n :: s) :=
  ⟨fun k =>
    have h : k.val < n * s.prod := by simpa [List.prod_cons] using k.isLt
    have hp : 0 < s.prod := by
      rcases Nat.eq_zero_or_pos s.prod with hp | hp
      · rw [hp, Nat.mul_zero] at h
        exact absurd h (Nat.not_lt_zero _)
      · exact hp
    let i : Fin n := ⟨k.val / s.prod, (Nat.div_lt_iff_lt_mul hp).mpr k.isLt⟩
    let j : Fin s.prod := ⟨k.val % s.prod, Nat.mod_lt _ hp⟩
    (X i).data j⟩

/--
index the tensor physically, i.e. calculate the (row-major (C-style)) index in the data vector
given:
  - `indices` - the indices of the tensor
  - `shape` - the shape of the tensor
assuming that indices and shape have the same length
-/
def Tensor.physicalIndex (indices : List ℕ) (shape : List ℕ) : ℕ :=
  let (res, _) := List.foldr
    (fun (i, d) (acc, mult) => (acc + i * mult, mult * d))
    (0, 1)
    (indices.zip shape)
  res

/--
calculate the logical indices of a tensor given the physical index
given:
  - `index` - the physical index of the tensor
  - `shape` - the shape of the tensor
-/
def Tensor.logicalIndices (index : ℕ) (shape : List ℕ) : List ℕ :=
  -- if shape.any (· == 0) then List.replicate shape.length 0 else
  let (res, _) := List.foldr
    (fun d (acc, rem) => (rem % d :: acc, rem / d))
    ([], index)
    shape
  res

def Tensor.map (f : α → β) (X : Tensor α s) : Tensor β s :=
  ⟨X.data.map f⟩

def NDArray.map (f : α → β) (X : NDArray α s) : NDArray β s :=
  ⟨fun i => f (X.data i)⟩

-- Helper: Element-wise zip with function
def Tensor.map₂ (f : α → β → γ) (X : Tensor α s) (Y : Tensor β s) : Tensor γ s :=
  ⟨X.data.map₂ f Y.data⟩

