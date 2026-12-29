module

public import Def.Data.Tensor.Defs.Part3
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

