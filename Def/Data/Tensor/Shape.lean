module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat

@[expose] public section
open Tensor


/--
The shape of the tensor (the list of its dimension sizes).
Mirrors the read-only attribute
[`torch.Tensor.shape`](https://docs.pytorch.org/docs/stable/tensors.html#tensor-attributes).
-/
def Tensor.shape (_ : Tensor α s) : List ℕ := s

