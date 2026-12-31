module
public import Instance.LinearAlgebra.Matrix.Matmul
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Structure.Torch.Tensor.FunctionSize
@[expose] public section

/-- Normalize the remaining axes after reducing a batched product over its batch. -/
instance instCoeBatchMatmulEraseZero {α : Type*} {b m k n : ℕ} :
    CoeOut (NDArray α ((List.matmul_shape [b, m, k] [b, k, n]).eraseIdx 0))
      (NDArray α [m, n]) where
  coe X := X

/-- Normalize the remaining axes after reducing a batched product over its batch. -/
instance instCoeOutTorchTensorMatmulEraseZero {α : Type _} {b m k n : Nat} :
    CoeOut (Torch.Tensor α ((List.matmul_shape [b, m, k] [b, k, n]).eraseIdx 0))
      (Torch.Tensor α [m, n]) where
  coe X := X
