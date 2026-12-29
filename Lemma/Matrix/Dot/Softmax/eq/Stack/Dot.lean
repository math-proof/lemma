import Initialize.Tactic.Attr.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Mul
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/--
Scaled dot-product attention as a matrix product: multiplying the row-normalised exponential
weights by the values is the same as taking the softmax-weighted combination of the value rows,

\[
\left(\frac{e^{A_{ij}}}{\sum_k e^{A_{ik}}}\right)_{ij}V
=\Bigl[\operatorname{vecMul}\Bigl(\frac{e^{A_{i\cdot}}}{\sum_k e^{A_{ik}}},V\Bigr)\Bigr]_i.
\]
-/
@[path]
private lemma main
  {n d : ℕ}
  {A : ℝ ^ (n × n)}
  {V : ℝ ^ (n × d)} :
-- imply
  (Matrix.of fun i j => Real.exp (A i j) / ∑ k, Real.exp (A i k)) * V =
    Matrix.of fun i => Matrix.vecMul (fun j => Real.exp (A i j) / ∑ k, Real.exp (A i k)) V := by
-- proof
  ext i l
  rfl


-- created on 2026-11-29
