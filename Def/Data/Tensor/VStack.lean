module

public import Def.Data.Tensor.Defs.Part4
public import Instance.Data.Tensor.Defs.Part2

@[expose] public section
open Tensor


/--
[vstack](https://docs.pytorch.org/docs/stable/generated/torch.vstack.html)

Vertical concatenation along the first axis. Stacking tensors with matching trailing shape.
-/
def Tensor.vstack (A : Tensor α (n :: s)) (B : Tensor α (m :: s)) :
    Tensor α ((n + m) :: s) :=
  ⟨cast (by simp [Nat.right_distrib]) (A.data ++ B.data)⟩

/-- Rows below `n` come from `A`; rows `n + j` come from `B`. -/
def NDArray.vstack (A : NDArray α (n :: s)) (B : NDArray α (m :: s)) :
    NDArray α ((n + m) :: s) :=
  ⟨cast (by simp [Nat.right_distrib]) (Fin.append A.data B.data)⟩
