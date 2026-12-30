module
public import Def.Tensor_Append.Tensor_AppendBroadcastShape.EqLengthS.Tensor_Append
@[expose] public section
open List Tensor


/--
[torch.tensordot](https://docs.pytorch.org/docs/stable/generated/torch.tensordot.html)
-/
def Tensor.tensordot [Mul α] [Add α] [Zero α] (X : Tensor α (s ++ [m, n])) (Y : Tensor α (s' ++ [n, k])) : Tensor α (List.broadcast_shape s s' ++ [m, k]) :=
  if h : s.length < s'.length then
    let X := X.reshape (s'.take (s'.length - s.length) ++ s ++ [m, n]) (by simp)
    cast (congrArg (Tensor α) (by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      .
        grind
      .
        grind
      .
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith_Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ))
    (matmul X Y (by grind))
  else if h : s.length > s'.length then
    let Y := Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by simp)
    cast (congrArg (Tensor α) (by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      .
        grind
      .
        grind
      .
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith__Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ))
    (matmul X Y (by grind))
  else
    matmul X Y (by grind)

/-- Same tensor dot product as `Tensor.tensordot`, indexed by `Fin`. -/
def NDArray.tensordot [Mul α] [Add α] [Zero α]
    (X : NDArray α (s ++ [m, n]))
    (Y : NDArray α (s' ++ [n, k])) :
    NDArray α (List.broadcast_shape s s' ++ [m, k]) :=
  if h : s.length < s'.length then
    let X := X.reshape (s'.take (s'.length - s.length) ++ s ++ [m, n]) (by simp)
    cast (congrArg (NDArray α) (by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      .
        grind
      .
        grind
      .
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith_Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ))
    (NDArray.matmul X Y (by grind))
  else if h : s.length > s'.length then
    let Y := Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by simp)
    cast (congrArg (NDArray α) (by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      .
        grind
      .
        grind
      .
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith__Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ))
    (NDArray.matmul X Y (by grind))
  else
    NDArray.matmul X Y (by grind)

/-- Batched matrix contraction. Batch axes are right-aligned.
Both inputs share the contraction dimension `n`. -/
def Torch.Tensor.tensordot.{u} {α : Type u} {s : List Nat} {m n : Nat} {s' : List Nat} {k : Nat} [Mul α] [Add α] [Zero α]
    (X : Torch.Tensor α (s ++ [m, n])) (Y : Torch.Tensor α (s' ++ [n, k])) :
    Torch.Tensor α (List.broadcast_shape s s' ++ [m, k]) :=
  if h : s.length = s'.length then
    Torch.Tensor.matmul X Y h
  else
    ⟨fun i => Torch.Tensor.matmul.contract X Y n
      (Torch.Tensor.matmul.coords.{u} (List.broadcast_shape s s' ++ [m, k]) i)⟩
