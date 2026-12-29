module
public import Def.LinearAlgebra.Matrix.ToTensor
public import Def.Tensor_Cons_Shape.FunctionFin_Tensor_Shape.Nat
public import Def.Tensor.Tensor_Cons_Shape.FunctionFin_Tensor_Shape.Nat
public import Instance.Coe.Type.Tensor
public import Def.Tensor.Tensor_Cons.FunctionFin_Tensor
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
  coe A := Torch.Tensor.Stack r fun i => Torch.Tensor.Stack c fun j => (A i j : Torch.Tensor α [])
