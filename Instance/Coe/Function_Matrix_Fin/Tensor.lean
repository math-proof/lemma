module
public import Def.Tensor_Cons_Shape.FunctionFin_Tensor_Shape.Nat
public import Def.Tensor.Tensor_Cons_Shape.FunctionFin_Tensor_Shape.Nat
public import Instance.Coe.Type.Tensor
public import Instance.Coe.Matrix_Fin.Tensor
public import Def.Tensor.Tensor_Cons.FunctionFin_Tensor
@[expose] public section

/-- Stack matrices in batch, row, column order. -/
instance instCoeBatchMatrixNDArray {α : Type*} {b m n : ℕ} :
    Coe (Fin b → Matrix (Fin m) (Fin n) α) (NDArray α [b, m, n]) where
  coe A := NDArray.Stack b fun i => NDArray.Stack m fun j =>
    NDArray.Stack n fun k => (A i j k : NDArray α [])

/-- Stack matrices in batch, row, column order. -/
instance instCoeBatchMatrixTorchTensor {α : Type _} {b m n : Nat} :
    Coe (Fin b → Matrix (Fin m) (Fin n) α) (Torch.Tensor α [b, m, n]) where
  coe A := Torch.Tensor.Stack b fun i => (A i : Torch.Tensor α [m, n])
