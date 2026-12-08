import Def.Matrix.Matrix
import Def.Data.Vector.Functions
import Initialize.Tactic.Attr.Basic
import Instance.Analysis.SpecialFunctions.Exponential
import Instance.LinearAlgebra.Matrix.Div
import Mathlib.Data.Matrix.Mul
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.LinearAlgebra.Matrix.GetElem
import Def.Function.Function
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
