module
public import Structure.Data.Tensor.Defs
public import Structure.Torch.Tensor.FunctionSize
@[expose] public section


instance : Coe α (Tensor α []) where
  coe x := ⟨[x], by simp⟩

instance : Coe α (NDArray α []) where
  coe x := ⟨fun _ => x⟩

instance instCoeTorchTensorNil {α : Type _} : Coe α (Torch.Tensor α []) where
  coe x := ⟨fun _ => x⟩
