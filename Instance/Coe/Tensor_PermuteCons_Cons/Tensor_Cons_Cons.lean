module
public import Structure.Data.Tensor.Defs
public import Structure.Torch.Tensor.FunctionSize
public import Notation.Data.Tensor.Permute
@[expose] public section


instance instCoeNDArrayPermute01 {α : Type*} {m n : ℕ} {s : List ℕ} :
  Coe (NDArray α ((m :: n :: s).permute 0 1)) (NDArray α (n :: m :: s)) where
  coe X := X

instance instCoeTorchTensorPermute01 {α : Type _} {m n : Nat} {s : List Nat} :
    Coe (Torch.Tensor α ((m :: n :: s).permute 0 1)) (Torch.Tensor α (n :: m :: s)) where
  coe X := X
