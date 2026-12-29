module

public import Def.Data.Tensor.Defs.Part3
public import Def.ListNat.ListNat.ListNat

@[expose] public section
open Tensor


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

