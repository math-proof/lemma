module

public import Def.Matrix_Fin.Matrix_Fin.FunctionIntFunction_Bool.Int

@[expose] public section

/-- Keep entries on or above the given diagonal, as in
[`torch.triu`](https://docs.pytorch.org/docs/stable/generated/torch.triu.html).
The default offset is zero (the main diagonal). Positive offsets lie above it. -/
def Matrix.triu {m n : ℕ} {α : Type*} [Zero α]
    (X : Matrix (Fin m) (Fin n) α) (diagonal : ℤ := 0) : Matrix (Fin m) (Fin n) α :=
  X.masked_fill diagonal (· < ·)

/-- Keep entries on or below the given diagonal, as in
[`torch.tril`](https://docs.pytorch.org/docs/stable/generated/torch.tril.html).
The default offset is zero (the main diagonal). Positive offsets lie above it. -/
def Matrix.tril {m n : ℕ} {α : Type*} [Zero α]
    (X : Matrix (Fin m) (Fin n) α) (diagonal : ℤ := 0) : Matrix (Fin m) (Fin n) α :=
  X.masked_fill diagonal (· > ·)
