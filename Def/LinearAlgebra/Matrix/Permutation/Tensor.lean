module

public meta import Lean
public import Instance.Data.Tensor.Tensor
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.Stack.Unexpander
public import Def.Tensor.Unexpander

@[expose] public section

/--
Elementary row-scale matrix

\[
(1+(k-1)\,\delta_{i,i_0})\,\delta_{i,j}
\]

i.e. the identity with the `i₀`-th diagonal entry replaced by `k`.
Determinant: `k`.
-/
def MulMatrix [Ring α] [CharZero α] (n i₀ : ℕ) (k : α) : Tensor α [n, n] :=
  [i < n] [j < n]
    ((Bool.toNat (i = j) : Nat) : Tensor α []) *
      (1 + (k - 1) * (Bool.toNat ((i : ℕ) = i₀) : α))


/--
Elementary row-add matrix

multiply the `i₀`-th row by `k` and add it to the `j₀`-th row
(left-multiplication); equivalently for columns on the right.
-/
def AddMatrix [Ring α] [CharZero α] (n i₀ j₀ : ℕ) (k : α := 1) : Tensor α [n, n] :=
  [i < n] [j < n]
    (if i₀ = j₀ then
      ((Bool.toNat (j = i) : Nat) : Tensor α [])
    else if (i : ℕ) = j₀ then
      if (j : ℕ) = i₀ then
        (1 : Tensor α []) * k
      else
        ((Bool.toNat ((j : ℕ) = j₀) : Nat) : Tensor α [])
    else
      ((Bool.toNat (j = i) : Nat) : Tensor α []))
