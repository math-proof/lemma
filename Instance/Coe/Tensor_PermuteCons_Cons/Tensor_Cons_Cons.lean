module
public import Structure.Data.Tensor.Defs
@[expose] public section


instance instCoeNDArrayPermute01 {α : Type*} {m n : ℕ} {s : List ℕ} :
  Coe (NDArray α ((m :: n :: s).permute 0 1)) (NDArray α (n :: m :: s)) where
  coe X := X
