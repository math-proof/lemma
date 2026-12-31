module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Analysis.SpecialFunctions.Trigonometric.Part2
public import Def.Tensor.Tensor
@[expose] public section

open Tensor


instance [Cot α] : Cot (Tensor α s) where
  cot := Tensor.cot

instance [Cot α] : Cot (NDArray α s) where
  cot := NDArray.cot

instance [Cot α] : Cot (Torch.Tensor α s) where
  cot := Torch.Tensor.cot
