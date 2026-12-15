import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.Data.Fin.Trigonometric
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix


/--
attribute generated:
- [path](?lemma=Matrix.SinVstack.eq.Vstack_Sin)
- [comm](?lemma=Matrix.Vstack_Sin.eq.SinVstack)
-/
@[path, comm]
private lemma main
  [Sin α]
-- given
  (A : α ^ [n, s])
  (B : α ^ [m, s]) :
-- imply
  (Matrix.vstack A B).sin = Matrix.vstack A.sin B.sin := by
-- proof
  ext i j
  simp [Matrix.vstack, Function.sin, Sin.sin]
  split_ifs <;> rfl


-- created on 2023-06-08
-- updated on 2026-12-12
