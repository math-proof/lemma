module
public import Def.Tensor.Nat
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Data.List.List.Basic
public import Def.Data.Tensor.Resize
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
public import Def.Data.Tensor.Prod
public import Def.Tensor.Tensor.DvdProdS.ListNat
public import Def.Data.Tensor.Unsqueeze
public import Def.Tensor.Tensor_Set.Nat.FinLength
public import Notation.Data.Tensor.Permute
public import Def.Tensor.Type
public import Def.Tensor_Cons_Cons.Tensor_Cons_ConsAdd.Tensor_Cons_Cons
public import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
public import Def.Tensor_Cons.Tensor_ConsAdd.Tensor_Cons
public import Def.Slice.FunFinS.Nat
public import Lemma.Bool.HEq.All_HEq
public import Lemma.Nat.Le_Sub_1.of.Lt
public import Lemma.Nat.LtAddS.is.Lt
public import Lemma.Nat.MulMul.eq.Mul_Mul
public import Lemma.List.MapEnumerateCons.eq.Cons_MapEnumerate.All_Eq
public import Lemma.List.HeadD.eq.Get_0.GtLength_0
public import Lemma.List.LengthDrop_1.ge.Sub_1.GeLength.Gt_1
public import Lemma.List.GtLength_0.In_CartesianProduct
public import Lemma.List.EqConsGet_0Tail.GtLength_0
public import Lemma.List.GtLength_0.GtLengthTake
public import Lemma.List.In_CartesianProduct.In_CartesianProductCons
public import Lemma.List.Lt.In_CartesianProductCons
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
public import Lemma.Tensor.GtLength_0.of.GtLength_0
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength
public import Def.Tensor.Tensor_Tail.FinLength
@[expose] public section
open Bool Nat Int List Tensor


/--
Represents a mathematical object with indices.
X[i, j, k].shape = X.shape.drop 3
-/
def Tensor.getElem (base : Tensor α s) (indices : List ℕ) (h : indices ∈ (s.take indices.length).cartesianProduct) : Tensor α (s.drop indices.length) :=
  match indices with
  | .nil =>
    base
  | index :: indices =>
    have h_pos := GtLength_0.In_CartesianProduct h
    have h_pos := GtLength_0.GtLengthTake h_pos
    have h_in : index :: indices ∈ (s[0] :: s.tail.take indices.length).cartesianProduct := by rwa [← EqConsGet_0Tail.GtLength_0 h_pos] at h
    have h := In_CartesianProduct.In_CartesianProductCons h_in
    have := Lt.In_CartesianProductCons h_in
    cast (by simp) (getElem (base.get ⟨index, by rwa [Length.eq.Get_0.of.GtLength_0 h_pos base]⟩) indices h)

/--
mimics tensor slicing in libraries like PyTorch: X[start:stop:step]
-/
def Tensor.getSlice
  (X : Tensor α s)
  (slice : Slice) :
  Tensor α (slice.length X.length :: s.tail) :=
  let tensors := (List.Vector.indices slice X.length).map fun i =>
    (X.get i).data
  ⟨cast (by simp) tensors.flatten⟩

/-- Infoview: reverse `getSlice` to Python/PyTorch slice syntax. -/
@[app_unexpander Tensor.getSlice]
meta def Tensor.getSlice.unexpand := Slice.getSliceUnexpand

/-- Same slice as `Tensor.getSlice`, indexed by `Fin`. -/
def NDArray.getSlice (X : NDArray α s) (slice : Slice) :
  NDArray α (slice.length X.length :: s.tail) :=
  ⟨fun k =>
    have hsize : 0 < slice.length X.length * s.tail.prod :=
      Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
    have hwidth : 0 < s.tail.prod := Nat.pos_of_mul_pos_left hsize
    let row : Fin (slice.length X.length) :=
      ⟨k.val / s.tail.prod, (Nat.div_lt_iff_lt_mul hwidth).mpr k.isLt⟩
    let off : Fin s.tail.prod := ⟨k.val % s.tail.prod, Nat.mod_lt _ hwidth⟩
    (X.get (Slice.indices slice X.length row)).data off⟩

/-- Infoview: reverse `getSlice` to Python/PyTorch slice syntax. -/
@[app_unexpander NDArray.getSlice]
meta def NDArray.getSlice.unexpand := Slice.getSliceUnexpand

def Tensor.getSlices
  (X : Tensor α s)
  (slices : List Slice)
  {h_shape : slices.length ≤ s.length} :
  Tensor α ((slices.enumerate.map fun ⟨i, index⟩ => index.length s[i]) ++ s.drop slices.length) :=
  match h_slice : slices with
  | .nil =>
    X
  | index :: slices =>
    match h_slices : slices with
    | .nil =>
      have := Length.eq.Get_0.of.GtLength_0 (s := s) (by simpa [h_shape]) X
      have : (index.length X.length :: s.tail).prod = (index.length s[0] :: List.drop 1 s).prod := by
        aesop
      (⟨cast (by rw [this]) (X.getSlice index).data⟩ : Tensor α (index.length s[0] :: s.drop 1))
    | slices'h :: slices't => by
      have h_shape : s.length ≥ (index :: slices).length:= by
        aesop
      have : s.length > slices.length := by
        aesop
      have : (s.drop 1).length ≥ slices.length:= by
        simp
        apply Le_Sub_1.of.Lt this
      let shape := slices.enumerate.map fun ⟨i, index⟩ => index.length (s.drop 1)[i]
      let s_rest := (s.drop 1).drop slices.length
      let indices :
        List.Vector (Fin s[0]) (index.length s[0]) :=
        List.Vector.indices index s[0]
      let tensors :
        List.Vector (List.Vector α (shape.prod * s_rest.prod)) (index.length s[0]) :=
        indices.map fun i : Fin s[0] =>
          have : i < X.length := by
            simp_all [Length.eq.Get_0.of.GtLength (by assumption) X]
          let ti : Tensor α (s.drop 1) := ⟨(X.get ⟨i.val, this⟩).data.val, by simp⟩
          have h_shape : slices.length ≤ (s.drop 1).length := LengthDrop_1.ge.Sub_1.GeLength.Gt_1 (by simp_all) h_shape
          let sliced : Tensor α (shape ++ s_rest) := getSlices ti slices (h_shape := h_shape)
          have h_eq : (shape ++ s_rest).prod = shape.prod * s_rest.prod := by
            simp
          cast (by rw [h_eq]) sliced.data
      have h_cons : index.length s[0] :: shape = (index :: slices).enumerate.map (fun ⟨i, index⟩ => index.length s[i]) := by
        simp [shape]
        let g := fun x : Fin slices.length × Slice => x.2.length s[x.1.val + 1]
        let f := fun x : Fin (slices.length + 1) × Slice => x.2.length s[x.1]
        have h_all : ∀ (i: Fin slices.length) (a : Slice), f ⟨
            ⟨i + 1, by
              rw [LtAddS.is.Lt]
              simp
            ⟩,
            a
          ⟩ = g ⟨i, a⟩ := by
          intro i a
          simp [f]
          simp [g]
        have := MapEnumerateCons.eq.Cons_MapEnumerate.All_Eq h_all index
        simp [f] at this
        rw [this]
      have h_prod : index.length s[0] * shape.prod = ((index :: slices).enumerate.map (fun ⟨i, index⟩ => index.length s[i])).prod := by
        rw [← h_cons]
        simp
      have h_length : slices.length = slices't.length + 1 := by
        rw [h_slices]
        simp_all
      refine ⟨cast ?_ tensors.flatten⟩
      simp [Mul_Mul.eq.MulMul]
      rw [h_prod]
      simp [← h_length]
      congr
      .
        apply HEq.All_HEq
        .
          intros
          congr <;>
            simp_all
        .
          simp_all
      .
        simp [s_rest]
        rw [add_comm]
