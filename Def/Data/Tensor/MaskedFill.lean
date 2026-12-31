module

public meta import Lean
public import Instance.Data.Tensor.Tensor
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.Stack.Unexpander
public import Def.Tensor.Unexpander
public import Lemma.List.EqCons_Tail.NeLength_0

@[expose] public section

open List Tensor


/--
[masked_fill](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.masked_fill.html)
-/
def Tensor.masked_fill [Zero α] (X : Tensor α s) (d : ℤ) (cmp : ℤ → ℤ → Bool) : Tensor α s :=
  if h_s : s.length > 2 then
    cast
      (by
        rw [HeadD.eq.Get.NeLength_0 (by linarith)]
        rw [EqCons_Tail.NeLength_0 (by linarith)]
      )
      (Tensor.OfVector (X.toVector.map (·.masked_fill d cmp)))
  else if h_s : s.length < 2 then
    X
  else
    have h_s : s.length = 2 := by grind
    match h : s with
    | [m, n] =>
      [i < m] [j < n] (if cmp (j - i) d then 0 else (X.get ⟨i, by simp [Tensor.length]⟩).get ⟨j, by simp [Tensor.length]⟩)


def NDArray.masked_fill [Zero α] (X : NDArray α s) (d : ℤ) (cmp : ℤ → ℤ → Bool) : NDArray α s :=
  ⟨fun k =>
    if s.length < 2 then
      X.data k
    else
      let n := s.reverse.headD 1
      let m := (s.reverse.drop 1).headD 1
      if cmp (((k.val % n : ℕ) : ℤ) - (((k.val / n) % m : ℕ) : ℤ)) d then 0 else X.data k⟩

