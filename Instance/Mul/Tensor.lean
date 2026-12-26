module
public import Def.Data.Tensor.Defs.Part2
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_Mul_Tensor [Mul α] : Mul (Tensor α s) where
  mul A B := ⟨A.data * B.data⟩

instance instTensorPart2_Mul_NDArray [Mul α] : Mul (NDArray α s) where
  mul A B := ⟨fun i => A.data i * B.data i⟩
