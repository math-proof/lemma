module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Analysis.SpecialFunctions.Trigonometric.Part2
public import Def.Tensor.Tensor
@[expose] public section

open Tensor


instance [Cos α] : Cos (Tensor α s) where
  cos := Tensor.cos

instance [Cos α] : Cos (NDArray α s) where
  cos := NDArray.cos

instance [Cos α] : Cos (Torch.Tensor α s) where
  cos := Torch.Tensor.cos
