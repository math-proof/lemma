module

public import Def.Data.Tensor.Defs
public import Def.Data.Tensor.Defs.Part2
public import Def.Data.Tensor.Defs.Part4
public import Def.Data.List.List.Basic
public import Def.Data.Tensor.Resize
public import Def.Data.Tensor.Shape
public import Def.Data.Tensor.Sum
public import Def.Data.Tensor.Mean
public import Def.Data.Tensor.Bmm
public import Def.Data.Tensor.Prod
public import Def.Data.Tensor.Reshape
public import Def.Data.Tensor.Unsqueeze
public import Def.Data.Tensor.Repeat
public import Notation.Data.Tensor.Permute
public import Def.Data.Tensor.Item
public import Def.Data.Tensor.HStack
public import Def.Data.Tensor.VStack
public import Def.Slice.FunFinS.Nat
public import Lemma.Bool.HEq.of.All_HEq
public import Lemma.Nat.Le_Sub_1.of.Lt
public import Theorem.Nat.LtAddS.is.Lt
public import Lemma.Nat.MulMul.eq.Mul_Mul
public import Lemma.List.MapEnumerate.eq.Cons_MapEnumerate.of.All_Eq
public import Lemma.List.HeadD.eq.Get_0.of.GtLength_0
public import Lemma.List.LengthDrop_1.ge.Sub_1.of.GeLength.Gt_1
public import Lemma.List.GtLength_0.of.Cons.in.CartesianProduct
public import Lemma.List.EqCons_Tail.of.GtLength_0
public import Lemma.List.LengthTake.gt.Zero.of.LengthTake.gt.Zero
public import Lemma.List.In_CartesianProduct.of.In_CartesianProductCons
public import Lemma.List.Lt.of.In_CartesianProductCons
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
public import Lemma.Tensor.GtLength_0.of.GtLength_0
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength

@[expose] public section
open Bool Nat Int List Tensor


def Tensor.get (X : Tensor α s) (i : Fin X.length) : Tensor α s.tail :=
  have h_i := i.isLt
  have h_GtLength_0 := GtLength_0.of.GtLength_0 (X := X) (by linarith)
  have h_EqHeadD := HeadD.eq.Get_0.of.GtLength_0 h_GtLength_0 1
  have := (Length.eq.Get_0.of.GtLength_0 h_GtLength_0 X).symm
  X.toVector[i]

def NDArray.get (X : NDArray α s) (i : Fin X.length) : NDArray α s.tail :=
  match s with
  | [] => Fin.elim0 i
  | n :: s' =>
    ⟨fun j =>
      have h : i.val < n := by simpa [NDArray.length] using i.isLt
      X.data ⟨i.val * s'.prod + j.val, by
        have h₁ : i.val * s'.prod + j.val < (i.val + 1) * s'.prod := by
          rw [Nat.succ_mul]
          exact Nat.add_lt_add_left j.isLt _
        have h₂ : (i.val + 1) * s'.prod ≤ n * s'.prod :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
        exact Nat.lt_of_lt_of_le h₁ h₂⟩⟩

/--
Represents a mathematical object with indices.
X[i, j, k].shape = X.shape.drop 3
-/
def Tensor.getElem (base : Tensor α s) (indices : List ℕ) (h : indices ∈ (s.take indices.length).cartesianProduct) : Tensor α (s.drop indices.length) :=
  match indices with
  | .nil =>
    base
  | index :: indices =>
    have h_pos := GtLength_0.of.Cons.in.CartesianProduct h
    have h_pos := LengthTake.gt.Zero.of.LengthTake.gt.Zero h_pos
    have h_in : index :: indices ∈ (s[0] :: s.tail.take indices.length).cartesianProduct := by rwa [← EqCons_Tail.of.GtLength_0 h_pos] at h
    have h := In_CartesianProduct.of.In_CartesianProductCons h_in
    have := Lt.of.In_CartesianProductCons h_in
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
    | slices'h :: slices't =>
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
          have h_shape : slices.length ≤ (s.drop 1).length := LengthDrop_1.ge.Sub_1.of.GeLength.Gt_1 (by simp_all) h_shape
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
        have := MapEnumerate.eq.Cons_MapEnumerate.of.All_Eq h_all index
        simp [f] at this
        rw [this]
      have h_prod : index.length s[0] * shape.prod = ((index :: slices).enumerate.map (fun ⟨i, index⟩ => index.length s[i])).prod := by
        rw [← h_cons]
        simp
      have h_length : slices.length = slices't.length + 1 := by
        rw [h_slices]
        simp_all
      ⟨
        cast (by
            simp [← MulMul.eq.Mul_Mul]
            rw [h_prod]
            simp [← h_length]
            congr
            .
              apply HEq.of.All_HEq
              .
                intros
                congr <;>
                  simp_all
              .
                simp_all
            .
              simp [s_rest]
              rw [add_comm]
          )
          tensors.flatten
      ⟩
