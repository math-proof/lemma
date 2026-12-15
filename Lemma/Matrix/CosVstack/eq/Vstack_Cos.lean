import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.Data.Fin.Trigonometric
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix


/--
attribute generated:
- [path](?lemma=Matrix.CosVstack.eq.Vstack_Cos)
- [comm](?lemma=Matrix.Vstack_Cos.eq.CosVstack)
-/
@[path, comm]
private lemma main
  [Cos α]
-- given
  (A : α ^ [n, s])
  (B : α ^ [m, s]) :
-- imply
  (Matrix.vstack A B).cos = Matrix.vstack A.cos B.cos := by
-- proof
  ext i j
  simp [Matrix.vstack, Function.cos, Cos.cos]
  split_ifs <;> rfl


-- created on 2023-06-08
-- updated on 2026-12-12
