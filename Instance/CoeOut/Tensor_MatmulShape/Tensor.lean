module
public import Instance.LinearAlgebra.Matrix.Matmul
@[expose] public section

/-- Normalize the shape of a batched product without changing its data.
    `CoeOut` infers the contracted dimension `k` from the source shape. -/
instance instCoeBatchMatmul {α : Type*} {b m k n : ℕ} :
    CoeOut (NDArray α (Tensor.matmul_shape [b, m, k] [b, k, n]))
      (NDArray α [b, m, n]) where
  coe X := cast (congrArg (NDArray α) (by simp [Tensor.matmul_shape, Tensor.broadcast_shape])) X
