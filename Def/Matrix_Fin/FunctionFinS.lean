module
public import Def.FunctionFin.Fin
public import Mathlib.Data.Matrix.Basic
@[expose] public section


/-- The first column attaining the maximum in each row of a matrix with at least one column. -/
noncomputable def Matrix.argmax {m n : ℕ} {α : Type*} [NeZero n] [LinearOrder α]
    (A : Matrix (Fin m) (Fin n) α) : Fin m → Fin n :=
  fun i => Function.finArgmax (A i)
