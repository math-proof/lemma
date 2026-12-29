module
public import Structure.Data.Tensor.Defs
public import Structure.Torch.Tensor.FunctionSize
public import Notation.Data.Tensor.Permute
@[expose] public section


instance instCoeNDArrayPermute02 {α : Type*} {m n r : ℕ} {s : List ℕ} :
  Coe (NDArray α ((m :: n :: r :: s).permute 0 2)) (NDArray α (n :: r :: m :: s)) where
  coe X := X

instance instCoeTorchTensorPermute02 {α : Type _} {m n r : Nat} {s : List Nat} :
    Coe (Torch.Tensor α ((m :: n :: r :: s).permute 0 2)) (Torch.Tensor α (n :: r :: m :: s)) where
  coe X := X
