module
public import Def.Tensor.Nat
public import Def.Data.Tensor.Defs
public import Def.Data.Tensor.Defs.Part2
@[expose] public section


def Tensor.get (X : Tensor α s) (i : Fin X.length) : Tensor α s.tail :=
  X.toVector[i]'(by cases s <;> [exact Fin.elim0 i; exact i.isLt])

def NDArray.get (X : NDArray α s) (i : Fin X.length) : NDArray α s.tail :=
  match s with
  | [] => Fin.elim0 i
  | _ :: _ => X.toVector i

/-- Select one index of the leading axis. -/
def Torch.Tensor.get {α : Type _} {s : List Nat} (X : Torch.Tensor α s) (i : Fin X.length) :
    Torch.Tensor α s.tail :=
  match s with
  | [] => Fin.elim0 i
  | _ :: _ => ⟨fun j => X.data (i, j)⟩
