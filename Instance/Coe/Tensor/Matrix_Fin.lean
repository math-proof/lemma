module
public import Def.LinearAlgebra.Matrix.ToTensor
public import Def.Tensor.Tensor_Tail.FinLength
public import Def.Tensor.Type
public import Mathlib.Data.Matrix.Basic
@[expose] public section

instance instCoeTensorMatrix {α : Type*} {r c : ℕ} :
    Coe (Tensor α [r, c]) (Matrix (Fin r) (Fin c) α) where
  coe := Tensor.toMatrixElem

instance instCoeNDArrayMatrix {α : Type*} {r c : ℕ} :
    Coe (NDArray α [r, c]) (Matrix (Fin r) (Fin c) α) where
  coe X := Matrix.of fun i j => ((X.get i).get j).item

instance instCoeTorchTensorMatrix {α : Type _} {r c : Nat} :
    Coe (Torch.Tensor α [r, c]) (Matrix (Fin r) (Fin c) α) where
  coe X := Matrix.of fun i j => ((X.get i).get j).item
