module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_One_Tensor [One α] : One (Tensor α s) := ⟨⟨One.one⟩⟩

instance instTensorPart2_One_NDArray [One α] : One (NDArray α s) where
  one := ⟨fun _ => 1⟩
