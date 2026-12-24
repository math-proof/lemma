module
public import Structure.Data.Tensor.Defs
@[expose] public section


instance instCoeNDArrayPermute02 {α : Type*} {m n r : ℕ} {s : List ℕ} :
  Coe (NDArray α ((m :: n :: r :: s).permute 0 2)) (NDArray α (n :: r :: m :: s)) where
  coe X := X
