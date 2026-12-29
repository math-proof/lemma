module
public import Mathlib.Data.Matrix.Basic
@[expose] public section


/-- Multiply the factors in increasing index order, starting with the identity matrix. -/
def Function.matProd {n m : ℕ} {α : Type*} [Semiring α]
    (f : Fin m → Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  match m, f with
  | 0, _ => 1
  | k + 1, g => matProd (m := k) (fun i => g i.castSucc) * g (Fin.last k)
