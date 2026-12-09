module

public import Instance.Data.Tensor.Tensor
public import Lemma.Nat.NotLt.is.Ge
public import Lemma.List.EqSetInsertIdxEraseIdx.of.GtLength
public import Lemma.List.GtLengthInsertIdxEraseIdx.of.GtLength
public import Lemma.List.EqEraseIdx.of.LeLength

@[expose] public section

open List Tensor Nat


def Tensor.keepdim (X : Tensor α (s.eraseIdx dim)) : Tensor α s :=
  if h : dim < s.length then
    cast
      (by simp [List.EqSetInsertIdxEraseIdx.of.GtLength h])
      ((X.unsqueeze dim).repeat ⟨dim, GtLengthInsertIdxEraseIdx.of.GtLength h 1⟩ s[dim])
  else
    cast (by rw [EqEraseIdx.of.LeLength (Ge.of.NotLt h)]) X

/-- The `NDArray` counterpart of `Tensor.keepdim`. -/
def NDArray.keepdim {s : List ℕ} {dim : ℕ} (X : NDArray α (s.eraseIdx dim)) : NDArray α s :=
  if h : dim < s.length then
    cast
      (by simp [List.EqSetInsertIdxEraseIdx.of.GtLength h])
      ((X.unsqueeze dim).repeat ⟨dim, GtLengthInsertIdxEraseIdx.of.GtLength h 1⟩ s[dim])
  else
    cast (by rw [EqEraseIdx.of.LeLength (Ge.of.NotLt h)]) X

