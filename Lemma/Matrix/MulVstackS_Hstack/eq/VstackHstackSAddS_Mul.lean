import Initialize.Tactic.Attr.Basic
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Syntax.LinearAlgebra.Matrix.Pow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic


/--
Block multiplication of a `2 × 2` stack of horizontal concatenations:

\[
\begin{pmatrix} A & B \\ C & D \end{pmatrix}
\begin{pmatrix} X & Y \\ U & V \end{pmatrix}
=
\begin{pmatrix}
A X + B U & A Y + B V \\
C X + D U & C Y + D V
\end{pmatrix}.
\]
-/
@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A : α ^ [n, k])
  (B : α ^ [n, l])
  (C : α ^ [m, k])
  (D : α ^ [m, l])
  (X : α ^ [k, p])
  (Y : α ^ [k, q])
  (U : α ^ [l, p])
  (V : α ^ [l, q]) :
-- imply
  Matrix.vstack (Matrix.hstack A B) (Matrix.hstack C D) *
      Matrix.vstack (Matrix.hstack X Y) (Matrix.hstack U V) =
    Matrix.vstack (Matrix.hstack (A * X + B * U) (A * Y + B * V))
      (Matrix.hstack (C * X + D * U) (C * Y + D * V)) := by
-- proof
  ext i j
  simp only [Matrix.mul_apply, Matrix.vstack, Matrix.hstack, Matrix.of_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]
  if hi : (i : ℕ) < n then
    if hj : (j : ℕ) < p then
      simp [hi, hj]
    else
      simp [hi, hj]
  else
    if hj : (j : ℕ) < p then
      simp [hi, hj]
    else
      simp [hi, hj]


-- created on 2026-11-29
