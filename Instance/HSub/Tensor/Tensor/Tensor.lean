module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
public import Instance.HSub.Tensor.Type.Tensor
@[expose] public section

open Bool Nat Int List Lean

instance instTensorPart2_HSub_Tensor_Tensor_Tensor [Sub α] : HSub (Tensor α s) (Tensor α []) (Tensor α s) where
  hSub A B := A - B.data[0]

instance instTensorPart2_HSub_NDArray_NDArray_NDArray [Sub α] : HSub (NDArray α s) (NDArray α []) (NDArray α s) where
  hSub A B := ⟨fun i => A.data i - B.data ⟨0, by simp⟩⟩
