module
public import Def.Data.Tensor.Defs.Part2
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_Add_Tensor [Add α] : Add (Tensor α s) where
  add A B := ⟨A.data + B.data⟩

instance instTensorPart2_Add_NDArray [Add α] : Add (NDArray α s) where
  add A B := ⟨fun i => A.data i + B.data i⟩
