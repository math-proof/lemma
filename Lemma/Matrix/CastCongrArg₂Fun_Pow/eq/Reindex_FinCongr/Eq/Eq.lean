import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow
import Mathlib.LinearAlgebra.Matrix.Defs
open Matrix


/-- Casting a `Fin`-matrix along equalities of its two dimensions is reindexing each axis by `finCongr`. -/
@[path]
private lemma main
  {m n m' n' : ℕ}
-- given
  (h_m : m = m')
  (h_n : n = n')
  (A : α ^ [m, n]) :
-- imply
  cast (congrArg₂ (fun a b => α ^ [a, b]) h_m h_n) A =
    Matrix.reindex (finCongr h_m) (finCongr h_n) A := by
-- proof
  subst h_m
  subst h_n
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_refl]


-- created on 2026-12-14
