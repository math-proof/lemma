module
public import Structure.Torch.Tensor.FunctionSize
public import Def.Function.Function
public import Syntax.Data.Tensor.Stack.Basic
@[expose] public section


/-- Normalize exponentials along the selected axis, defaulting to the last.
A scalar or an axis past the shape is treated as a singleton. -/
noncomputable def Torch.Tensor.softmax {α : Type _} {s : List Nat} [Exp α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α s :=
  match s, d with
  | [], _ => ⟨fun i => Function.softmax (fun _ : Fin 1 => X.data i) 0⟩
  | n :: _, 0 => ⟨fun i => Function.softmax (fun j : Fin n => X.data (j, i.2)) i.1⟩
  | _ :: t, d + 1 => ⟨fun i =>
      (Torch.Tensor.softmax (s := t) ⟨fun j => X.data (i.1, j)⟩ d).data i.2⟩

/--
Identity matrix of size `n x n` as a tensor that mimics the behavior of `torch.eye` or `sympy.Identity`.
- [sympy.Identity](https://github.com/sympy/sympy/blob/master/sympy/matrices/expressions/special.py#L104)
- [torch.eye](https://docs.pytorch.org/docs/stable/generated/torch.eye.html)
-/
def Tensor.eye [AddMonoidWithOne α] [CharZero α] (n : ℕ) : Tensor α [n, n] := [i < n] [j < n] ((decide (i = j)).toNat)

/-- Flat array representation of [torch.eye](https://docs.pytorch.org/docs/stable/generated/torch.eye.html). -/
def NDArray.eye [AddMonoidWithOne α] [CharZero α] (n : ℕ) : NDArray α [n, n] :=
  ⟨fun k =>
    have hprod : [n, n].prod = n * n := by simp
    let p := (finProdFinEquiv (m := n) (n := n)).symm (Fin.cast hprod k)
    (decide (p.1 = p.2)).toNat⟩

/-- Construct [torch.eye](https://docs.pytorch.org/docs/stable/generated/torch.eye.html) from row and column coordinates. -/
def Torch.Tensor.eye {α : Type _} [AddMonoidWithOne α] [CharZero α] (n : ℕ) : Torch.Tensor α [n, n] :=
  ⟨fun i => (decide (i.1 = i.2.1)).toNat⟩
