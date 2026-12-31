module
public import Def.LinearAlgebra.Matrix.ToTensor
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Instance.Coe.Type.Tensor
public import Def.FunctionFin_Tensor.Tensor_Cons
@[expose] public section

/-- Stack the rows of a matrix into a rank-two array. -/
instance instCoeMatrixNDArray {α : Type*} {r c : ℕ} :
    Coe (Matrix (Fin r) (Fin c) α) (NDArray α [r, c]) where
  coe A := NDArray.Stack r fun j => NDArray.Stack c fun k => (A j k : NDArray α [])

instance instCoeMatrixTensor {α : Type*} {r c : ℕ} :
    Coe (Matrix (Fin r) (Fin c) α) (Tensor α [r, c]) where
  coe := Matrix.toTensor

/-- Stack the rows of a matrix into a rank-two tensor. -/
instance instCoeMatrixTorchTensor {α : Type _} {r c : Nat} :
    Coe (Matrix (Fin r) (Fin c) α) (Torch.Tensor α [r, c]) where
  coe A := Function.Stack fun i => Function.Stack fun j => (A i j : Torch.Tensor α [])
