module
public import Def.Data.Tensor.Defs.Part2
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_Neg_Tensor [Neg α] : Neg (Tensor α s) where
  neg X := ⟨-X.data⟩

instance instTensorPart2_Neg_NDArray [Neg α] : Neg (NDArray α s) where
  neg X := ⟨fun i => -X.data i⟩
