module
public import Structure.Data.Tensor.Defs
@[expose] public section


instance : Coe α (Tensor α []) where
  coe x := ⟨[x], by simp⟩

instance : Coe α (NDArray α []) where
  coe x := ⟨fun _ => x⟩
