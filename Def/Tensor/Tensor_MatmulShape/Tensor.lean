module
public import Def.LinearAlgebra.Matrix.Matmul
public import Def.Tensor.Tensor
@[expose] public section


/-- Matrix-product contraction, using the row-major array view. -/
def Torch.Tensor.einsum {α : Type _} {s s' : List Nat} [Mul α] [Add α] [Zero α]
    (X : Torch.Tensor α s) (Y : Torch.Tensor α s') : Torch.Tensor α (List.matmul_shape s s') :=
  (X.toNDArray.einsum Y.toNDArray).toTorch
