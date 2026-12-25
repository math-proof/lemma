module
public import Structure.Data.Tensor.Defs
@[expose] public section


instance {α : Type*} {n : ℕ} : Coe (Fin n → α) (NDArray α [n]) where
  coe v := ⟨fun i => v[Fin.cast (show [n].prod = n by simp) i]⟩
