module

public import Def.Data.Tensor.MaskedFill

@[expose] public section

open Tensor


/--
[torch.triu](https://docs.pytorch.org/docs/stable/generated/torch.triu.html)
-/
def Tensor.triu [Zero α] (X : Tensor α s) (diagonal : ℤ) : Tensor α s := X.masked_fill diagonal (· < ·)

/-- Same triangular mask as `Tensor.triu`, indexed directly by the flat `NDArray` data. -/
def NDArray.triu [Zero α] (X : NDArray α s) (diagonal : ℤ) : NDArray α s :=
  X.masked_fill diagonal (· < ·)

