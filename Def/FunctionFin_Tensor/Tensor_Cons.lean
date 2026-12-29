module
public import Structure.Torch.Tensor.FunctionSize
public import Def.Data.Tensor.Defs.Part3
@[expose] public section


/-- Stack a family of tensors along a new leading axis. -/
def Function.Stack {n : Nat} (f : Fin n → Torch.Tensor α s) :
    Torch.Tensor α (n :: s) :=
  ⟨fun idx => (f idx.1).data idx.2⟩

/--
[stack](https://docs.pytorch.org/docs/stable/generated/torch.stack.html)
-/
def Stack (n : ℕ) (f : Fin n → Tensor α shape) : Tensor α (n :: shape) :=
  Tensor.OfVector ((List.Vector.range n).map f)

def NDArray.Stack (n : ℕ) (f : Fin n → NDArray α shape) : NDArray α (n :: shape) :=
  NDArray.OfVector f
