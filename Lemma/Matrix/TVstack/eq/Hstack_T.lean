import Initialize.Tactic.Attr.Basic
import Def.LinearAlgebra.Matrix.HStack
import Def.LinearAlgebra.Matrix.VStack
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix
open scoped Matrix


/--
Transposing a vertical stack gives the horizontal stack of the transposes:

\[
\begin{pmatrix} A \\ B \end{pmatrix}^{\top}
=
\begin{pmatrix} A^{\top} & B^{\top} \end{pmatrix}.
\]
-/
@[path]
private lemma main
-- given
  {n m d : ℕ}
  (A : α ^ [n, d])
  (B : α ^ [m, d]) :
-- imply
  (Matrix.vstack A B)ᵀ = Matrix.hstack Aᵀ Bᵀ := by
-- proof
  ext i j
  simp only [Matrix.transpose_apply, Matrix.vstack, Matrix.hstack, Matrix.of_apply]


-- created on 2026-11-29
