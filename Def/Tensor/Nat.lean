module
public import Structure.Data.Tensor.Defs
@[expose] public section


def Tensor.length (X : Tensor α s) : ℕ :=
  match s with
  | [] => 0
  | length :: _ => length

def NDArray.length (X : NDArray α s) : ℕ :=
  match s with
  | [] => 0
  | length :: _ => length

/-- Leading axis length, or `0` for a scalar. -/
def Torch.Tensor.length {α : Type _} {s : List Nat} (_ : Torch.Tensor α s) : Nat :=
  s.headD 0
