module
public import Instance.LinearAlgebra.Matrix.Matmul
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Structure.Torch.Tensor.FunctionSize
@[expose] public section

/-- Normalize the shape of a batched product without changing its data.
    `CoeOut` infers the contracted dimension `k` from the source shape. -/
instance instCoeBatchMatmul {α : Type*} {b m k n : ℕ} :
    CoeOut (NDArray α (List.matmul_shape [b, m, k] [b, k, n]))
      (NDArray α [b, m, n]) where
  coe X := cast (congrArg (NDArray α) (by simp [List.matmul_shape, List.broadcast_shape])) X

/-- Normalize the shape of a batched product without changing its data. -/
instance instCoeOutTorchTensorMatmul {α : Type _} {b m k n : Nat} :
    CoeOut (Torch.Tensor α (List.matmul_shape [b, m, k] [b, k, n])) (Torch.Tensor α [b, m, n]) where
  coe X := cast (congrArg (Torch.Tensor α) (by simp [List.matmul_shape, List.broadcast_shape])) X
