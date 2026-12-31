module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
public import Instance.HAdd.Tensor.Type.Tensor
@[expose] public section

open Bool Nat Int List Lean

instance instTensorPart2_HAdd_Tensor_Tensor_Tensor [Add α] : HAdd (Tensor α s) (Tensor α []) (Tensor α s) where
  hAdd A B := A + B.data[0]
