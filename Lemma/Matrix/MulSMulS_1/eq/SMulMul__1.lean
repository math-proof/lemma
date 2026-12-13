import Initialize.Tactic.Attr.Basic
import Theorem.Matrix.Eq_Mul.Type.Type.Function
import Mathlib.Data.Matrix.Mul
import Syntax.LinearAlgebra.Matrix.Pow


/--
The product of two diagonal matrices, written as row scalings of the identity:

\[
(a\bullet 1)\,(b\bullet 1)=(a\odot b)\bullet 1.
\]
-/
@[path]
private lemma main
  [Semiring α]
-- given
  (a b : Fin d → α) :
-- imply
  a • (1 : α ^ [d, d]) * b • (1 : α ^ [d, d]) =
    (a * b) • (1 : α ^ [d, d]) := by
-- proof
  have h (v : Fin d → α) : v • (1 : α ^ [d, d]) = Matrix.diagonal v := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.vec_smul_apply, hij]
  rw [h a, h b, h (a * b)]
  apply Matrix.diagonal_mul_diagonal


-- created on 2026-11-29
-- updated on 2026-12-13
