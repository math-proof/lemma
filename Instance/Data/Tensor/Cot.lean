module

public import Def.Data.Tensor.Defs.Part3
public import Def.ListNat.ListNat.ListNat
public import Def.Analysis.SpecialFunctions.Trigonometric.Part2
public import Def.Data.Tensor.Cot
@[expose] public section

open Tensor


instance [Cot α] : Cot (Tensor α s) where
  cot := Tensor.cot

instance [Cot α] : Cot (NDArray α s) where
  cot := NDArray.cot

