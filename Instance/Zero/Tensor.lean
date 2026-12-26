module
public import Def.Data.Tensor.Defs.Part2
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_Zero_Tensor [Zero α] : Zero (Tensor α s) := ⟨⟨Zero.zero⟩⟩

instance instTensorPart2_Zero_NDArray [Zero α] : Zero (NDArray α s) where
  zero := ⟨fun _ => 0⟩
