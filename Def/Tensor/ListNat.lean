module
public import Structure.Data.Tensor.Defs
@[expose] public section


/-- The dimension sizes of a [tensor](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.shape.html). -/
def Tensor.shape (_ : Tensor α s) : List ℕ := s

/-- Read the [shape](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.shape.html) of a flat array. -/
def NDArray.shape (_ : NDArray α s) : List ℕ := s

/-- Return the [shape](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.shape.html) of a Torch tensor. -/
def Torch.Tensor.shape {α : Type _} {s : List ℕ} (_ : Torch.Tensor α s) : List ℕ := s
