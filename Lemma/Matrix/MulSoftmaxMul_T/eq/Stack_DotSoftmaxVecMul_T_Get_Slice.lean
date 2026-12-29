import Def.Matrix.Matrix
import Instance.Analysis.SpecialFunctions.Exponential
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Instance.GetElem.Matrix.Type.Function.Fun_True
open scoped Matrix


/--
The `(i, j)` entry of the softmax-weighted value matrix is the softmax of the
`i`-th logit row dotted with the `j`-th column of the values.

By convention, the scale \(1/\sqrt d\) of scaled dot-product attention is
absorbed into \(Q\), so the formula carries no explicit \(\sqrt d\).
-/
@[path]
private lemma main
-- given
  (Q K V : ℝ ^ (n × d)) :
-- imply
  (Q * Kᵀ).softmax * V =
    [i < n][j < d]
      Function.softmax (Q[i] ᵥ* Kᵀ) ⬝ᵥ V[:, j] := by
-- proof
  ext i j
  simp [Matrix.mul_apply, Function.softmax, Matrix.softmax, Matrix.of_apply, dotProduct]
  rfl


-- created on 2023-05-22
-- updated on 2026-12-15
