module

public import Instance.Data.Tensor.Exp
public import Def.Data.Tensor.Sum
public import Def.Data.Tensor.Utils

@[expose] public section

open Tensor


/--
[softmax](https://pytorch.org/docs/stable/generated/torch.nn.functional.softmax.html)
-/
def Tensor.softmax [Exp α] (x : Tensor α s) (dim : ℕ := s.length - 1) : Tensor α s :=
  let x_exp := Exp.exp x
  x_exp / (x_exp.sum dim).keepdim

/-- Same softmax as `Tensor.softmax`, indexed directly by the flat `NDArray` data. -/
def NDArray.softmax [Exp α] (x : NDArray α s) (dim : ℕ := s.length - 1) : NDArray α s :=
  let x_exp := Exp.exp x
  x_exp / (x_exp.sum dim).keepdim

