module
public import Def.Tensor.Tensor_InsertIdx.Nat
public import Def.Tensor.Tensor_Set.Nat.FinLength
public import Notation.Data.Tensor.Permute
public import Def.Tensor.Tensor_EraseIdx.Nat
public import Instance.Mul.Tensor
public import Def.Data.Tensor.Unsqueeze
@[expose] public section
open List


/--
[bmm](https://docs.pytorch.org/docs/stable/generated/torch.bmm.html)
-/
def Tensor.bmm {α : Type _} {batch_size : List Nat} {m k n : Nat}
    [Mul α] [Add α] [Zero α]
    (A : Tensor α (batch_size ++ [m, k])) (B : Tensor α (batch_size ++ [k, n])) :
    Tensor α (batch_size ++ [m, n]) :=
  let A : Tensor α (batch_size ++ [m, 1, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx]) (A.unsqueeze (batch_size.length + 1))
  let A : Tensor α (batch_size ++ [m, n, k]) := cast (by simp) (A.repeat ⟨batch_size.length + 1, by simp⟩ n)
  let B : Tensor α (batch_size ++ [n, k]) := cast (by simp_all [SwapAppend.eq.Append_Swap.of.LeLength.LeLength]) B.T
  let B : Tensor α (batch_size ++ [1, n, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength]) (B.unsqueeze batch_size.length)
  let B : Tensor α (batch_size ++ [m, n, k]) := cast (by simp) (B.repeat ⟨batch_size.length, by simp⟩ m)
  cast (by simp_all [EraseIdxAppend.eq.Append_EraseIdx]) ((A * B).sum (batch_size.length + 2))

/-- Same batch matmul as `Tensor.bmm`, using direct `Fin`-indexed NDArray operations. -/
def NDArray.bmm {α : Type _} {batch_size : List Nat} {m k n : Nat}
    [Mul α] [Add α] [Zero α]
    (A : NDArray α (batch_size ++ [m, k])) (B : NDArray α (batch_size ++ [k, n])) :
    NDArray α (batch_size ++ [m, n]) :=
  let A : NDArray α (batch_size ++ [m, 1, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx]) (A.unsqueeze (batch_size.length + 1))
  let A : NDArray α (batch_size ++ [m, n, k]) := cast (by simp) (A.repeat ⟨batch_size.length + 1, by simp⟩ n)
  let B : NDArray α (batch_size ++ [n, k]) := cast (by simp_all [SwapAppend.eq.Append_Swap.of.LeLength.LeLength]) B.T
  let B : NDArray α (batch_size ++ [1, n, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength]) (B.unsqueeze batch_size.length)
  let B : NDArray α (batch_size ++ [m, n, k]) := cast (by simp) (B.repeat ⟨batch_size.length, by simp⟩ m)
  cast (by simp_all [EraseIdxAppend.eq.Append_EraseIdx]) ((A * B).sum (batch_size.length + 2))

/-- Multiply corresponding matrices with identical batch dimensions. -/
def Torch.Tensor.bmm {α : Type _} {s : List Nat} {m k n : Nat}
    [Mul α] [Add α] [Zero α]
    (A : Torch.Tensor α (s ++ [m, k])) (B : Torch.Tensor α (s ++ [k, n])) :
    Torch.Tensor α (s ++ [m, n]) :=
  let A : Torch.Tensor α (s ++ [m, 1, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx]) (A.unsqueeze (s.length + 1))
  let A : Torch.Tensor α (s ++ [m, n, k]) := cast (by simp) (A.repeat ⟨s.length + 1, by simp⟩ n)
  let B : Torch.Tensor α (s ++ [n, k]) := cast (by simp_all [SwapAppend.eq.Append_Swap.of.LeLength.LeLength]) B.T
  let B : Torch.Tensor α (s ++ [1, n, k]) := cast (by simp_all [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength]) (B.unsqueeze s.length)
  let B : Torch.Tensor α (s ++ [m, n, k]) := cast (by simp) (B.repeat ⟨s.length, by simp⟩ m)
  cast (by simp_all [EraseIdxAppend.eq.Append_EraseIdx]) ((A * B).sum (s.length + 2))
