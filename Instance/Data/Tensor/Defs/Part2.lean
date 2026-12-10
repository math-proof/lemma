module

public import Batteries.Data.List.Lemmas
public import Def.Data.Nat.Nat
public import Instance.Data.Vector.Vector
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
public import Def.Data.Tensor.Defs.Part2

@[expose] public section

open Bool Nat Int List Lean


instance [Zero α] : Zero (Tensor α s) := ⟨⟨Zero.zero⟩⟩

instance [One α] : One (Tensor α s) := ⟨⟨One.one⟩⟩

instance [Zero α] : Zero (NDArray α s) where
  zero := ⟨fun _ => 0⟩

instance [One α] : One (NDArray α s) where
  one := ⟨fun _ => 1⟩

instance [AddMonoidWithOne α] [CharZero α] : NatCast (Tensor α []) where
  natCast n := ⟨[n], by simp⟩

instance [AddMonoidWithOne α] [CharZero α] : NatCast (NDArray α []) where
  natCast n := ⟨fun _ => n⟩

instance [NNRatCast α] : NNRatCast (Tensor α s) where
  nnratCast q := ⟨NNRatCast.nnratCast q⟩

instance [Add α] : Add (Tensor α s) where
  add A B := ⟨A.data + B.data⟩

instance [Add α] : Add (NDArray α s) where
  add A B := ⟨fun i => A.data i + B.data i⟩

instance [Add α] : HAdd (Tensor α s) α (Tensor α s) where
  hAdd A b := ⟨A.data + b⟩

instance [Add α] : HAdd (NDArray α s) α (NDArray α s) where
  hAdd A b := ⟨fun i => A.data i + b⟩

instance [Add α] : HAdd (Tensor α s) (Tensor α []) (Tensor α s) where
  hAdd A B := A + B.data[0]

instance [Sub α] : HSub (Tensor α s) α (Tensor α s) where
  hSub A b := ⟨A.data - b⟩

instance [Sub α] : HSub (NDArray α s) α (NDArray α s) where
  hSub A b := ⟨fun i => A.data i - b⟩

instance [Sub α] : HSub (Tensor α s) (Tensor α []) (Tensor α s) where
  hSub A B := A - B.data[0]

instance [Mul α] : Mul (Tensor α s) where
  mul A B := ⟨A.data * B.data⟩

instance [Mul α] : Mul (NDArray α s) where
  mul A B := ⟨fun i => A.data i * B.data i⟩

instance [Mul α] : HMul (Tensor α s) (Tensor α []) (Tensor α s) where
  hMul A b := ⟨A.data * b.data[0]⟩

instance [Mul α] : HMul α (Tensor α s) (Tensor α s) where
  hMul a B := ⟨a * B.data⟩

instance [Mul α] : HMul α (NDArray α s) (NDArray α s) where
  hMul a B := ⟨fun i => a * B.data i⟩

instance [Mul α] : HMul (Tensor α s) α (Tensor α s) where
  hMul A b := ⟨A.data * b⟩

instance [Mul α] : HMul (NDArray α s) α (NDArray α s) where
  hMul A b := ⟨fun i => A.data i * b⟩

instance [Mul α] : HMul (NDArray α s) (NDArray α []) (NDArray α s) where
  hMul A B := ⟨fun i => A.data i * B.data ⟨0, by simp⟩⟩

instance [Div α] : Div (Tensor α s) where
  div A B := ⟨A.data / B.data⟩

instance [Div α] : Div (NDArray α s) where
  div A B := ⟨fun i => A.data i / B.data i⟩

instance [Div α] : HDiv (Tensor α s) α (Tensor α s) where
  hDiv A b := ⟨A.data / b⟩

instance [Div α] : HDiv (NDArray α s) α (NDArray α s) where
  hDiv A b := ⟨fun i => A.data i / b⟩

instance [Div α] : HDiv (Tensor α s) (Tensor α []) (Tensor α s) where
  hDiv A b := ⟨A.data / b.data[0]⟩

instance [Div α] : HDiv (NDArray α s) (NDArray α []) (NDArray α s) where
  hDiv A b := ⟨fun i => A.data i / b.data ⟨0, by simp⟩⟩

instance [Neg α] : Neg (Tensor α s) where
  neg X := ⟨-X.data⟩

instance [Inv α] : Inv (Tensor α s) where
  inv X := ⟨X.data⁻¹⟩

instance [Neg α] : Neg (NDArray α s) where
  neg X := ⟨fun i => -X.data i⟩

instance [Inv α] : Inv (NDArray α s) where
  inv X := ⟨fun i => (X.data i)⁻¹⟩

instance [Sub α] : Sub (NDArray α s) where
  sub A B := ⟨fun i => A.data i - B.data i⟩

instance [SMul ℕ α] : SMul ℕ (NDArray α s) where
  smul n X := ⟨fun i => n • X.data i⟩

instance [SMul ℤ α] : SMul ℤ (NDArray α s) where
  smul n X := ⟨fun i => n • X.data i⟩

instance [Pow α ℕ] : Pow (NDArray α s) ℕ where
  pow X n := ⟨fun i => X.data i ^ n⟩

instance [Pow α ℤ] : Pow (NDArray α s) ℤ where
  pow X n := ⟨fun i => X.data i ^ n⟩

/--
Append two tensors with batching.
-/
instance : HAppend (Tensor α (b_z ++ m :: s)) (Tensor α (b_z ++ n :: s)) (Tensor α (b_z ++ (m + n) :: s)) where
  hAppend A B :=
    let a : List.Vector (List.Vector α (m * s.prod)) b_z.prod := cast (by simp) (A.data.splitAt b_z.length)
    let b : List.Vector (List.Vector α (n * s.prod)) b_z.prod := cast (by simp) (B.data.splitAt b_z.length)
    ⟨cast (congrArg (List.Vector α) (by grind)) (List.Vector.map₂ HAppend.hAppend a b).flatten⟩

/--
Append two NDArrays with batching.
-/
instance : HAppend (NDArray α (b_z ++ m :: s)) (NDArray α (b_z ++ n :: s)) (NDArray α (b_z ++ (m + n) :: s)) where
  hAppend A B :=
    let a : Fin b_z.prod → Fin (m * s.prod) → α :=
      cast (by simp) (Function.splitAt A.data b_z.length)
    let b : Fin b_z.prod → Fin (n * s.prod) → α :=
      cast (by simp) (Function.splitAt B.data b_z.length)
    have h_rows : m * s.prod + n * s.prod = (m + n) * s.prod := by
      rw [Nat.add_mul]
    have h_out : b_z.prod * ((m + n) * s.prod) = (b_z ++ (m + n) :: s).prod := by
      simp [List.prod_append, List.prod_cons]
    ⟨cast (congrArg (fun k => Fin k → α) h_out)
      (Function.flatten fun i =>
        cast (congrArg (fun k => Fin k → α) h_rows) (Fin.append (a i) (b i)))⟩

instance [LE α] : LE (Tensor α s) where
  le A B := A.data ≤ B.data

instance [LE α] : LE (NDArray α s) where
  le A B := A.data ≤ B.data

instance [LT α] : LT (Tensor α s) where
  lt A B := A.data < B.data

instance [LT α] : LT (NDArray α s) where
  lt A B := ∀ i, A.data i < B.data i

