module
public import Instance.LinearAlgebra.Matrix.Matmul
@[expose] public section

/-- Normalize the remaining axes after reducing a batched product over its batch. -/
instance instCoeBatchMatmulEraseZero {α : Type*} {b m k n : ℕ} :
    CoeOut (NDArray α ((Tensor.matmul_shape [b, m, k] [b, k, n]).eraseIdx 0))
      (NDArray α [m, n]) where
  coe X := X
