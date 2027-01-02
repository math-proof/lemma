module
public import Def.Tensor.Tensor_Set.Nat.FinLength
public import Def.Data.Tensor.Unsqueeze
public import Lemma.List.EqSetInsertIdxEraseIdx.of.GtLength
public import Def.Tensor.Tensor_InsertIdx.Nat
@[expose] public section
open List Tensor Nat


/-- [keepdim](https://docs.pytorch.org/docs/stable/generated/torch.sum.html) broadcasts a reduction back across its original axis. -/
@[deprecated_arg dim d (since := "2027-01-02")]
def Tensor.keepdim (X : Tensor α (s.eraseIdx d)) : Tensor α s :=
  if h : d < s.length then
    cast
      (by simp [List.EqSetInsertIdxEraseIdx.of.GtLength h])
      ((X.unsqueeze d).repeat ⟨d, Lt_LengthInsertIdxEraseIdx.GtLength h 1⟩ s[d])
  else
    cast (by rw [EqEraseIdx.of.LeLength (Ge.of.NotLt h)]) X

/-- [keepdim](https://docs.pytorch.org/docs/stable/generated/torch.sum.html) for flat arrays. -/
@[deprecated_arg dim d (since := "2027-01-02")]
def NDArray.keepdim {s : List ℕ} {d : ℕ} (X : NDArray α (s.eraseIdx d)) : NDArray α s :=
  if h : d < s.length then
    cast
      (by simp [List.EqSetInsertIdxEraseIdx.of.GtLength h])
      ((X.unsqueeze d).repeat ⟨d, Lt_LengthInsertIdxEraseIdx.GtLength h 1⟩ s[d])
  else
    cast (by rw [EqEraseIdx.of.LeLength (Ge.of.NotLt h)]) X

/-- [keepdim](https://docs.pytorch.org/docs/stable/generated/torch.sum.html) for Torch tensors. -/
def Torch.Tensor.keepdim {s : List ℕ} {d : ℕ} (X : Torch.Tensor α (s.eraseIdx d)) : Torch.Tensor α s :=
  if h : d < s.length then
    cast
      (by simp [List.EqSetInsertIdxEraseIdx.of.GtLength h])
      ((X.unsqueeze d).repeat ⟨d, Lt_LengthInsertIdxEraseIdx.GtLength h 1⟩ s[d])
  else
    cast (by rw [EqEraseIdx.of.LeLength (Ge.of.NotLt h)]) X
