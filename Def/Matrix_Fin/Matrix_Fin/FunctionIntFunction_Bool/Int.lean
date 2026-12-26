module

public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-- A diagonal mask with zero fill, analogous to
[`torch.Tensor.masked_fill`](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.masked_fill.html).
Replace entry `(i, j)` by zero when `cmp (j - i) d` is true, using signed offsets. -/
def Matrix.masked_fill {m n : ℕ} {α : Type*} [Zero α]
    (X : Matrix (Fin m) (Fin n) α) (d : ℤ) (cmp : ℤ → ℤ → Bool) :
    Matrix (Fin m) (Fin n) α :=
  Matrix.of fun i j => if cmp ((j : ℤ) - (i : ℤ)) d then 0 else X i j
