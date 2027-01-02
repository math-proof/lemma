module
public import Def.Tensor.Tensor_Tail.FinLength
@[expose] public section


/-- [Torch indexing](https://docs.pytorch.org/docs/stable/tensors.html) on `Tensor`: slice the leading axis. -/
def Tensor.getSlice
  (X : Tensor α s)
  (a : Slice) :
  Tensor α (a.length X.length :: s.tail) :=
  let tensors := (List.Vector.indices a X.length).map fun i =>
    (X.get i).data
  ⟨cast (by simp) tensors.flatten⟩

/-- [Torch indexing](https://docs.pytorch.org/docs/stable/tensors.html) on `NDArray`: slice the leading axis. -/
def NDArray.getSlice (X : NDArray α s) (a : Slice) :
  NDArray α (a.length X.length :: s.tail) :=
  ⟨fun k =>
    have hsize : 0 < a.length X.length * s.tail.prod :=
      Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
    have hwidth : 0 < s.tail.prod := Nat.pos_of_mul_pos_left hsize
    let row : Fin (a.length X.length) :=
      ⟨k.val / s.tail.prod, (Nat.div_lt_iff_lt_mul hwidth).mpr k.isLt⟩
    let off : Fin s.tail.prod := ⟨k.val % s.tail.prod, Nat.mod_lt _ hwidth⟩
    (X.get (Slice.indices a X.length row)).data off⟩

/-- [Torch indexing](https://docs.pytorch.org/docs/stable/tensors.html) on `Torch.Tensor`: slice the leading axis. -/
def Torch.Tensor.getSlice (X : Torch.Tensor α s) (a : Slice) :
  Torch.Tensor α (a.length X.length :: s.tail) :=
  ⟨fun i => (X.get (a.indices X.length i.1)).data i.2⟩

/-- Infoview: reverse `getSlice` to Python/PyTorch slice syntax. -/
@[app_unexpander Tensor.getSlice]
meta def Tensor.getSlice.unexpand := Slice.getSliceUnexpand

/-- Infoview: reverse `getSlice` to Python/PyTorch slice syntax. -/
@[app_unexpander NDArray.getSlice]
meta def NDArray.getSlice.unexpand := Slice.getSliceUnexpand
