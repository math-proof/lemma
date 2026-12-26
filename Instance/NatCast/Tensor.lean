module
public import Def.Data.Tensor.Defs.Part2
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_NatCast_Tensor [AddMonoidWithOne α] [CharZero α] : NatCast (Tensor α []) where
  natCast n := ⟨[n], by simp⟩

instance instTensorPart2_NatCast_NDArray [AddMonoidWithOne α] [CharZero α] : NatCast (NDArray α []) where
  natCast n := ⟨fun _ => n⟩
