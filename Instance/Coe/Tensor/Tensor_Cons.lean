module
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
@[expose] public section

/-- Repeat an array along a new leading axis of the requested length. -/
instance instCoeBroadcastNDArray {α : Type*} {s : List ℕ} {b : ℕ} :
    Coe (NDArray α s) (NDArray α (b :: s)) where
  coe X := NDArray.Stack b fun _ => X

/-- Repeat a tensor along a new leading axis of the requested length. -/
instance instCoeBroadcastTorchTensor {α : Type _} {s : List Nat} {b : Nat} :
    Coe (Torch.Tensor α s) (Torch.Tensor α (b :: s)) where
  coe X := Function.Stack fun _ => X
