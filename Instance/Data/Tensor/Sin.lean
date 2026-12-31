module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Analysis.SpecialFunctions.Trigonometric.Part2
public import Def.Data.Tensor.Sin
@[expose] public section

open Tensor


instance [Sin α] : Sin (Tensor α s) where
  sin := Tensor.sin

instance [Sin α] : Sin (NDArray α s) where
  sin := NDArray.sin

