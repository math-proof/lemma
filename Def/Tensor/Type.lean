module
public import Structure.Data.Tensor.Defs
@[expose] public section


/--
[torch.Tensor.item](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.item.html)
-/
def Tensor.item (X : Tensor α []) : α :=
  X.data[0]

/--
The `NDArray` counterpart of `Tensor.item`.
-/
def NDArray.item (X : NDArray α []) : α :=
  X.data ⟨0, Nat.zero_lt_one⟩

/-- The single entry of a scalar tensor. -/
def Torch.Tensor.item {α : Type _} (X : Torch.Tensor α []) : α :=
  X.data PUnit.unit
