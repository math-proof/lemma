module
public import Lemma.List.Take.eq.Cons_TakeTail.of.Gt_0.GtLength_0
public import Def.Tensor.Matrix_Fin_Tensor
@[expose] public section
open List


/--
[torch.linalg.det](https://docs.pytorch.org/docs/stable/generated/torch.linalg.det.html)
Mirrors [sympy.det](https://github.com/sympy/sympy/blob/master/sympy/matrices/determinant.py).

Last two axes must be a square matrix `(*, n, n)`. The result has the batch shape `s.take (s.length - 2)`.
-/
def Tensor.det [CommRing α] (X : Tensor α s) : Tensor α (s.take (s.length - 2)) :=
  if h_s : s.length > 2 then
    cast
      (by
        apply congrArg (Tensor α)
        calc
          _ = s[0] :: s.tail.take (s.tail.length - 2) := by
            rw [HeadD.eq.Get_0.GtLength_0 (Nat.zero_lt_of_lt h_s) 1]
          _ = s[0] :: s.tail.take (s.length - 2 - 1) := by
            congr 1
            rw [length_tail, Nat.sub_sub, Nat.sub_sub]
          _ = s.take (s.length - 2) := by
            rw [← Take.eq.Cons_TakeTail.of.Gt_0.GtLength_0 (Nat.zero_lt_of_lt h_s) (Nat.sub_pos_of_lt h_s)]
      )
      (Tensor.OfVector (X.toVector.map det))
  else if h_s : s.length < 2 then
    0
  else
    have h_len : s.length = 2 := by omega
    match h : s with
    | [m, n] =>
      if h_eq : m = n then
        (cast (by simp [h_eq]) X : Tensor α [n, n]).toMatrix.det
      else
        0

/--
[torch.linalg.det](https://docs.pytorch.org/docs/stable/generated/torch.linalg.det.html)
The `NDArray` counterpart of `Tensor.det`, using direct `Fin`-indexed access.

Last two axes must be a square matrix `(*, n, n)`. The result has the batch shape
`s.take (s.length - 2)`; non-square and rank-below-2 shapes return zero.
-/
def NDArray.det [CommRing α] (X : NDArray α s) : NDArray α (s.take (s.length - 2)) :=
  if h_s : s.length > 2 then
    cast
      (by
        apply congrArg (NDArray α)
        calc
          _ = s[0] :: s.tail.take (s.tail.length - 2) := by
            rw [HeadD.eq.Get_0.GtLength_0 (Nat.zero_lt_of_lt h_s) 1]
          _ = s[0] :: s.tail.take (s.length - 2 - 1) := by
            congr 1
            rw [length_tail, Nat.sub_sub, Nat.sub_sub]
          _ = s.take (s.length - 2) := by
            rw [← Take.eq.Cons_TakeTail.of.Gt_0.GtLength_0 (Nat.zero_lt_of_lt h_s) (Nat.sub_pos_of_lt h_s)]
      )
      (NDArray.OfVector (fun i => NDArray.det (X.toVector i)))
  else if h_s : s.length < 2 then
    0
  else
    have h_len : s.length = 2 := by omega
    match h : s with
    | [m, n] =>
      if h_eq : m = n then
        (cast (by simp [h_eq]) X : NDArray α [n, n]).toMatrix.det
      else
        0

/-- [torch.linalg.det](https://docs.pytorch.org/docs/stable/generated/torch.linalg.det.html)
on Torch coordinates. Return zero for shapes without a square matrix suffix. -/
def Torch.Tensor.det {α : Type _} {s : List ℕ} [CommRing α]
  (X : Torch.Tensor α s) : Torch.Tensor α (s.take (s.length - 2)) :=
  match s with
  | [] | [_] => ⟨fun _ => 0⟩
  | [m, n] => ⟨fun _ => if h : m = n then
      let A (i j : Fin m) := X.data (i, Fin.cast h j, .unit)
      (Matrix.of A).det else 0⟩
  | _ :: m :: n :: t =>
    ⟨fun i => (Torch.Tensor.det (s := m :: n :: t) ⟨fun j => X.data (i.1, j)⟩).data i.2⟩
