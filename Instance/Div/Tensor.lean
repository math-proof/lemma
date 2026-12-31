module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_Div_Tensor [Div α] : Div (Tensor α s) where
  div A B := ⟨A.data / B.data⟩

instance instTensorPart2_Div_NDArray [Div α] : Div (NDArray α s) where
  div A B := ⟨fun i => A.data i / B.data i⟩
