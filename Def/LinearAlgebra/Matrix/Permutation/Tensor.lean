module

public import Def.Analysis.SpecialFunctions.TensorFunctions
public import Syntax.Data.Tensor.Stack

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
    ((KroneckerDelta i j : Nat) : Tensor α []) *
      (1 + (k - 1) * (KroneckerDelta (i : ℕ) i₀ : α))


/--
Elementary row-add matrix

multiply the `i₀`-th row by `k` and add it to the `j₀`-th row
(left-multiplication); equivalently for columns on the right.
-/
def AddMatrix [Ring α] [CharZero α] (n i₀ j₀ : ℕ) (k : α := 1) : Tensor α [n, n] :=
  [i < n] [j < n]
    (if i₀ = j₀ then
      ((KroneckerDelta j i : Nat) : Tensor α [])
    else if (i : ℕ) = j₀ then
      if (j : ℕ) = i₀ then
        (1 : Tensor α []) * k
      else
        ((KroneckerDelta (j : ℕ) j₀ : Nat) : Tensor α [])
    else
      ((KroneckerDelta j i : Nat) : Tensor α []))
