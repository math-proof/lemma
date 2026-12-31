module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section

open Bool Nat Int List Lean

instance instTensorPart2_NNRatCast_Tensor [NNRatCast α] : NNRatCast (Tensor α s) where
  nnratCast q := ⟨NNRatCast.nnratCast q⟩
