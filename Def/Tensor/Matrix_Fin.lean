module
public import Instance.Data.Tensor.Tensor
public import Instance.Coe.Type.Tensor
public import Def.Tensor.Type
@[expose] public section


/-- Matrix of the entries of a rank-two [tensor](https://docs.pytorch.org/docs/stable/tensors.html). -/
def Tensor.toMatrixElem {m n : ℕ} {α : Type*} (X : Tensor α [m, n]) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun i j => X[i, j].item

/-- Read the entries of a rank-two [tensor](https://docs.pytorch.org/docs/stable/tensors.html) from an NDArray. -/
def NDArray.toMatrixElem {m n : ℕ} {α : Type*} (X : NDArray α [m, n]) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun i j => ((X.get i).get j).item

/-- Read a rank-two [Torch tensor](https://docs.pytorch.org/docs/stable/tensors.html) at its row and column coordinates. -/
def Torch.Tensor.toMatrixElem {m n : ℕ} {α : Type _} (X : Torch.Tensor α [m, n]) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun i j => X.data (i, j, .unit)
