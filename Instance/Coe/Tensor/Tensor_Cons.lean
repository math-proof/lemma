module
public import Def.Tensor_Cons_Shape.FunctionFin_Tensor_Shape.Nat
public import Def.Tensor.Tensor_Cons_Shape.FunctionFin_Tensor_Shape.Nat
public import Def.Tensor.Tensor_Cons.FunctionFin_Tensor
@[expose] public section

/-- Repeat an array along a new leading axis of the requested length. -/
instance instCoeBroadcastNDArray {α : Type*} {s : List ℕ} {b : ℕ} :
    Coe (NDArray α s) (NDArray α (b :: s)) where
  coe X := NDArray.Stack b fun _ => X

/-- Repeat a tensor along a new leading axis of the requested length. -/
instance instCoeBroadcastTorchTensor {α : Type _} {s : List Nat} {b : Nat} :
    Coe (Torch.Tensor α s) (Torch.Tensor α (b :: s)) where
  coe X := Torch.Tensor.Stack b fun _ => X
