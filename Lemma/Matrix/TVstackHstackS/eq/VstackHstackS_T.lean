import Initialize.Tactic.Attr.Basic
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Mathlib.Data.Matrix.Basic
open Matrix
open scoped Matrix


/--
Transposing a `2 × 2` stack of horizontal concatenations swaps the off-diagonal blocks:

\[
\begin{pmatrix} A & B \\ C & D \end{pmatrix}^{\top}
=
\begin{pmatrix} A^{\top} & C^{\top} \\ B^{\top} & D^{\top} \end{pmatrix}.
\]
-/
@[path]
private lemma main
-- given
  {n m p q : ℕ}
  (A : Matrix (Fin n) (Fin p) α)
  (B : Matrix (Fin n) (Fin q) α)
  (C : Matrix (Fin m) (Fin p) α)
  (D : Matrix (Fin m) (Fin q) α) :
-- imply
  (Matrix.vstack (Matrix.hstack A B) (Matrix.hstack C D))ᵀ =
    Matrix.vstack (Matrix.hstack Aᵀ Cᵀ) (Matrix.hstack Bᵀ Dᵀ) := by
-- proof
  ext i j
  simp only [Matrix.transpose_apply, Matrix.vstack, Matrix.hstack, Matrix.of_apply]
  if hi : (i : ℕ) < p then
    if hj : (j : ℕ) < n then
      simp [hi, hj]
    else
      simp [hi, hj]
  else
    if hj : (j : ℕ) < n then
      simp [hi, hj]
    else
      simp [hi, hj]


-- created on 2026-11-29
