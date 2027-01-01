module
public import Structure.Torch.Tensor.FunctionSize
public import Structure.Data.Tensor.Defs
public import Def.Data.Vector.Basic
@[expose] public section


/-- Stack a family of tensors along a new leading axis. -/
def Function.Stack {n : ℕ} (f : Fin n → Torch.Tensor α s) :
  Torch.Tensor α (n :: s) :=
  ⟨fun idx => (f idx.1).data idx.2⟩

/-- [Stack](https://docs.pytorch.org/docs/stable/generated/torch.stack.html) a vector of equal-shaped tensors. -/
def Tensor.OfVector (X : List.Vector (Tensor α s) n) : Tensor α (n :: s) :=
  ⟨(X.map Tensor.data).flatten⟩

/-- [Stack](https://docs.pytorch.org/docs/stable/generated/torch.stack.html) flat arrays in index order. -/
def NDArray.OfVector (X : Fin n → NDArray α s) : NDArray α (n :: s) :=
  ⟨(X.map NDArray.data).flatten⟩

/-- [Stack](https://docs.pytorch.org/docs/stable/generated/torch.stack.html) a family of Torch tensors on a new leading axis. -/
def Torch.Tensor.OfVector {n : ℕ} (X : Fin n → Torch.Tensor α s) : Torch.Tensor α (n :: s) :=
  X.Stack

/--
[stack](https://docs.pytorch.org/docs/stable/generated/torch.stack.html)
-/
def Stack (n : ℕ) (f : Fin n → Tensor α shape) : Tensor α (n :: shape) :=
  Tensor.OfVector ((List.Vector.range n).map f)

def NDArray.Stack (n : ℕ) (f : Fin n → NDArray α shape) : NDArray α (n :: shape) :=
  NDArray.OfVector f
