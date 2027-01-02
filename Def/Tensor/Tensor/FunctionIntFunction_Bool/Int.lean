module
public import Syntax.Data.Tensor.Stack.Basic
@[expose] public section
open List Tensor


/--
[masked_fill](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.masked_fill.html)
-/
def Tensor.masked_fill [Zero α] (X : Tensor α s) (d : ℤ) (f : ℤ → ℤ → Bool) : Tensor α s :=
  if h_s : s.length > 2 then
    cast
      (by
        rw [HeadD.eq.Get.NeLength_0 (by linarith)]
        rw [EqCons_Tail.NeLength_0 (by linarith)]
      )
      (Tensor.OfVector (X.toVector.map (·.masked_fill d f)))
  else if h_s : s.length < 2 then
    X
  else
    have h_s : s.length = 2 := by grind
    match h : s with
    | [m, n] =>
      [i < m] [j < n] (if f (j - i) d then 0 else (X.get ⟨i, by simp [Tensor.length]⟩).get ⟨j, by simp [Tensor.length]⟩)

/-- [masked_fill](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.masked_fill.html) on flat indices. -/
def NDArray.masked_fill [Zero α] (X : NDArray α s) (d : ℤ) (f : ℤ → ℤ → Bool) : NDArray α s :=
  ⟨fun k =>
    if s.length < 2 then
      X.data k
    else
      let n := s.reverse.headD 1
      let m := (s.reverse.drop 1).headD 1
      if f (((k.val % n : ℕ) : ℤ) - ((k.val / n % m : ℕ) : ℤ)) d then 0 else X.data k⟩

/-- [masked_fill](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.masked_fill.html) on the final two axes of a Torch tensor. -/
def Torch.Tensor.masked_fill {α : Type _} {s : List Nat} [Zero α] (X : Torch.Tensor α s)
  (d : ℤ) (f : ℤ → ℤ → Bool) : Torch.Tensor α s :=
  ⟨fun i =>
    if s.length < 2 then X.data i
    else
      let k := (s.equivFin i).val
      let n := s.reverse.headD 1
      let m := (s.reverse.drop 1).headD 1
      if f (((k % n : ℕ) : ℤ) - ((k / n % m : ℕ) : ℤ)) d then 0 else X.data i⟩
