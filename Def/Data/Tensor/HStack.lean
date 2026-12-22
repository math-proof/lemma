module

public import Def.Data.Tensor.Defs.Part4
public import Instance.Data.Tensor.Defs.Part2

@[expose] public section
open Tensor


/--
[hstack](https://docs.pytorch.org/docs/stable/generated/torch.hstack.html)

Horizontal concatenation along the second axis. Rank ≥ 2 only (no 1D case).
-/
def Tensor.hstack (A : Tensor α (d :: n :: s)) (B : Tensor α (d :: m :: s)) :
    Tensor α (d :: (n + m) :: s) :=
  let A : Tensor α ([d] ++ n :: s) := A
  let B : Tensor α ([d] ++ m :: s) := B
  A ++ B

/-- Columns before `n` come from `A`; columns `n + j` come from `B`. -/
def NDArray.hstack (A : NDArray α (d :: n :: s)) (B : NDArray α (d :: m :: s)) :
    NDArray α (d :: (n + m) :: s) :=
  let A : NDArray α ([d] ++ n :: s) := A
  let B : NDArray α ([d] ++ m :: s) := B
  A ++ B

