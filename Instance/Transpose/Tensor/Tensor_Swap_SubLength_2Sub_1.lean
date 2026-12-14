module
public import Class.Transpose
public import Def.Data.Tensor.Permute


@[expose] public section


/-- Swap the last two axes of a tensor. -/
instance instTransposeTensor {α : Type*} {s : List ℕ} :
    Transpose (Tensor α s) (Tensor α (s.swap (s.length - 2) (s.length - 1))) where
  transpose := Tensor.T
