module

public import Lemma.List.Append.Eq
public import Lemma.List.AppendAppend.eq.Append_Append
public import Lemma.List.EqDrop_SubLength_2.GeLength_2
public import Lemma.List.Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0
public import Lemma.List.DropLast.eq.Take_SubLength_1
public import Lemma.List.EqAppendTake__ListGet.of.GeLength_2
public import Lemma.List.EraseIdx.eq.Append_Drop_Add_1
public import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx.of.LeLength
public import Lemma.List.ZipWith_Append.eq.AppendZipWithS
public import Lemma.List.ZipWith__Append.eq.AppendZipWithS
public import Instance.Data.Tensor.Tensor

@[expose] public section

open List Tensor


/--
[torch.matmul](https://docs.pytorch.org/docs/stable/generated/torch.matmul.html)

Mirrors [sympy.MatMul](https://github.com/sympy/sympy/blob/master/sympy/matrices/expressions/matmul.py).
-/
def Tensor.matmul [Mul α] [Add α] [Zero α] (X : Tensor α (s ++ [m, t])) (Y : Tensor α (s' ++ [t, k])) (h : s.length = s'.length) : Tensor α (List.broadcast_shape s s' ++ [m, k]) :=
  match s, s' with
  | [], [] =>
    bmm X Y
  | n :: s, n' :: s' =>
    have h : s.length = s'.length := by grind
    let X : Tensor α (n ⊔ n' :: s ++ [m, t]) := X.resize ⟨0, by grind⟩ (n ⊔ n')
    let Y : Tensor α (n ⊔ n' :: s' ++ [t, k]) := Y.resize ⟨0, by grind⟩ (n ⊔ n')
    cast
      (by
        congr
        simp [List.broadcast_shape]
        split_ifs
        repeat simp_all
      )
      (OfVector (List.Vector.map₂ (fun X Y => matmul X Y h) X.toVector Y.toVector))

/-- Same batched matrix product as `Tensor.matmul`, indexed by `Fin`. -/
def NDArray.matmul [Mul α] [Add α] [Zero α]
    (X : NDArray α (s ++ [m, t])) (Y : NDArray α (s' ++ [t, k]))
    (h : s.length = s'.length) :
    NDArray α (List.broadcast_shape s s' ++ [m, k]) :=
  match s, s' with
  | [], [] =>
    NDArray.bmm X Y
  | n :: s, n' :: s' =>
    have h : s.length = s'.length := by grind
    let X : NDArray α (n ⊔ n' :: s ++ [m, t]) := X.resize ⟨0, by grind⟩ (n ⊔ n')
    let Y : NDArray α (n ⊔ n' :: s' ++ [t, k]) := Y.resize ⟨0, by grind⟩ (n ⊔ n')
    cast
      (by
        congr
        simp [List.broadcast_shape]
        split_ifs
        repeat simp_all
      )
      (NDArray.OfVector (n := n ⊔ n') (fun i =>
        let Xi := X.get (Fin.cast (by simp [NDArray.length]) i)
        let Yi := Y.get (Fin.cast (by simp [NDArray.length]) i)
        NDArray.matmul Xi Yi h))

/-- Multiply matrices whose batch shapes have equal rank, broadcasting each batch axis. -/
def Torch.Tensor.matmul {α : Type _} {s : List Nat} {m t : Nat} {s' : List Nat} {k : Nat}
    [Mul α] [Add α] [Zero α]
    (X : Torch.Tensor α (s ++ [m, t])) (Y : Torch.Tensor α (s' ++ [t, k]))
    (h : s.length = s'.length) :
    Torch.Tensor α (List.broadcast_shape s s' ++ [m, k]) :=
  ⟨fun i => contract X Y t (coords (List.broadcast_shape s s' ++ [m, k]) i)⟩
where
  coords : (t : List Nat) → t.Size → List (Nat × Nat)
    | [], _ => []
    | n :: t, i => (i.1.val, n) :: coords t i.2
  read : (t : List Nat) → (t.Size → α) → List (Nat × Nat) → α
    | [], f, _ => f PUnit.unit
    | n :: t, f, (i, m) :: rest =>
      if h : i < n then read t (fun j => f (⟨i, h⟩, j)) rest
      else if h : 0 < n ∧ i < m / n * n then
        read t (fun j => f (⟨i % n, Nat.mod_lt _ h.1⟩, j)) rest
      else 0
    | _ :: _, _, [] => 0
  contract {u v : List Nat} (A : Torch.Tensor α u) (B : Torch.Tensor α v)
      (width : Nat) (out : List (Nat × Nat)) : α :=
    let a := u.length - 2
    let b := v.length - 2
    let batch := Nat.max a b
    let rowEnd := if u.length = 1 then batch else batch + 1
    let l := out.take rowEnd |>.drop (b - a)
    let r := out.take batch |>.drop (a - b)
    let col := out.drop rowEnd
    (List.ofFn fun j : Fin width =>
      read u A.data (l ++ [(j.val, width)]) * read v B.data (r ++ (j.val, width) :: col)).sum
