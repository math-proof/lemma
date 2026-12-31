module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Analysis.SpecialFunctions.Trigonometric.Part2

@[expose] public section

open Tensor


/--
[tan](https://pytorch.org/docs/stable/generated/torch.Tensor.tan.html)
Elementwise tangent. Available for `Tensor ℝ s` and `Tensor ℂ s` via `Tan`.
-/
def Tensor.tan [Tan α] (x : Tensor α s) : Tensor α s :=
  x.map Tan.tan

def NDArray.tan [Tan α] (x : NDArray α s) : NDArray α s :=
  x.map Tan.tan

