module
public import Def.Data.Tensor.Defs.Part2
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_Inv_Tensor [Inv α] : Inv (Tensor α s) where
  inv X := ⟨X.data⁻¹⟩

instance instTensorPart2_Inv_NDArray [Inv α] : Inv (NDArray α s) where
  inv X := ⟨fun i => (X.data i)⁻¹⟩
