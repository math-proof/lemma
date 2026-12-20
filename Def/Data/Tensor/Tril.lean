module

public import Def.Data.Tensor.MaskedFill

@[expose] public section

open Tensor


/--
[torch.tril](https://docs.pytorch.org/docs/stable/generated/torch.tril.html)
-/
def Tensor.tril [Zero α] (X : Tensor α s) (diagonal : ℤ) : Tensor α s := X.masked_fill diagonal (· > ·)

/-- Same triangular mask as `Tensor.tril`, indexed directly by the flat `NDArray` data. -/
def NDArray.tril [Zero α] (X : NDArray α s) (diagonal : ℤ) : NDArray α s :=
  X.masked_fill diagonal (· > ·)

