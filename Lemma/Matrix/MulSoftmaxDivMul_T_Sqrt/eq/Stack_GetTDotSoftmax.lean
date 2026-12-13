import Def.Matrix.Matrix
import Instance.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Defs
import Theorem.Matrix.Eq_Div.Type.Type.Type
import Theorem.Matrix.Eq_Mul.Type.Type.Type
import Theorem.Matrix.Eq_Sub.Type.Type.Type
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.Matrix.EqGet.Type
open Matrix Real
open scoped Matrix


/--
The `(i, j)` entry of the softmax-weighted value matrix is the softmax of the
`i`-th logit row dotted with the `j`-th column of the values:

\[
\bigl(((QK^{\top})/\sqrt d)_{\mathrm{softmax}}\,V\bigr)_{ij}
=\operatorname{softmax}\bigl((QK^{\top})_i/\sqrt d\bigr)\cdot V_{\cdot j}.
\]
-/
@[path]
private lemma main
-- given
  (Q K V : ℝ ^ [n, d]) :
-- imply
  (Q * Kᵀ / √(d : ℝ)).softmax * V =
    [i < n][j < d]
      Function.softmax ((Q * Kᵀ / √(d : ℝ)) i) ⬝ᵥ Vᵀ[j] := by
-- proof
  ext i j
  simp [Matrix.mul_apply, Function.softmax, Matrix.softmax, Matrix.of_apply, dotProduct]


-- created on 2023-05-22
