module
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor
@[expose] public section


instance [Coe α β] : Coe (Tensor α s) (Tensor β s) where
  coe X := X.map Coe.coe

instance [Coe α β] : Coe (NDArray α s) (NDArray β s) where
  coe X := X.map Coe.coe

instance instCoeTorchTensorMap {α β : Type _} {s : List Nat} [Coe α β] :
    Coe (Torch.Tensor α s) (Torch.Tensor β s) where
  coe X := X.map Coe.coe

/-- View a coordinate tensor as the row-major array of the same shape. -/
instance instCoeTorchTensorNDArray {α : Type _} {s : List Nat} :
    Coe (Torch.Tensor α s) (NDArray α s) where
  coe X := X.toNDArray

/-- View a row-major array as the coordinate tensor of the same shape. -/
instance instCoeNDArrayTorchTensor {α : Type _} {s : List Nat} :
    Coe (NDArray α s) (Torch.Tensor α s) where
  coe X := X.toTorch
