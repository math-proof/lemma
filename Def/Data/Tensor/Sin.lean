module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Analysis.SpecialFunctions.Trigonometric.Part2

@[expose] public section

open Tensor


/--
[sin](https://pytorch.org/docs/stable/generated/torch.Tensor.sin.html)
Elementwise sine. Available for `Tensor ℝ s` and `Tensor ℂ s` via `Sin`.
-/
def Tensor.sin [Sin α] (x : Tensor α s) : Tensor α s :=
  x.map Sin.sin

def NDArray.sin [Sin α] (x : NDArray α s) : NDArray α s :=
  x.map Sin.sin

