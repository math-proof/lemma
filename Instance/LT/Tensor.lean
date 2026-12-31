module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_LT_Tensor [LT α] : LT (Tensor α s) where
  lt A B := A.data < B.data

instance instTensorPart2_LT_NDArray [LT α] : LT (NDArray α s) where
  lt A B := ∀ i, A.data i < B.data i
