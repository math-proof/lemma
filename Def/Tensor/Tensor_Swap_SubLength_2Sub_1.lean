module
public import Def.Tensor.Tensor_Swap.Nat.Nat
@[expose] public section


def Tensor.T (X : Tensor α s) : Tensor α (s.swap (s.length - 2) (s.length - 1)) :=
  X.transpose (s.length - 2) (s.length - 1)

def NDArray.T (X : NDArray α s) : NDArray α (s.swap (s.length - 2) (s.length - 1)) :=
  X.transpose (s.length - 2) (s.length - 1)

/-- Transpose the last two axes. -/
def Torch.Tensor.T {α : Type _} {s : List Nat} (X : Torch.Tensor α s) :
    Torch.Tensor α (s.swap (s.length - 2) (s.length - 1)) :=
  X.transpose (s.length - 2) (s.length - 1)
