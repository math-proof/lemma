import Def.LinearAlgebra.Matrix.Exp
import Instance.Data.Nat.Nat
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Theorem.Matrix.Eq_Div.Type.Type.Type
import Theorem.Matrix.Eq_Mul.Type.Type.Type
import Theorem.Matrix.Eq_Sub.Type.Type.Type
import Instance.LinearAlgebra.Matrix.IsClose
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
import Lemma.Hyperreal.XEqExpAdd_NegInfty0
open Hyperreal
open scoped Matrix


/--
Entrywise masked exponential. The Boolean mask \(\mathfrak{M}\) is cast into \(\mathbb{R}^*\) by \(\mathrm{toNat}\), and off-support logits are sent to infinity. The exponential stays on the support, and the off-support entries are infinitesimal:

\[
\exp\bigl(A + (\mathfrak{M} - 1)\infty\bigr) \approx \exp(A) \odot \mathfrak{M}.
\]

\(\exp\) is entrywise, \(\odot\) is the Hadamard product, and \(\approx\) is entrywise closeness.
-/
@[path]
private lemma main
  {n : ℕ}
-- given
  (𝔐 : Bool ^ [n, n])
  (A : ℝ ^ [n, n]) :
-- imply
  (((A : ℝ* ^ [n, n]) + ((𝔐 : ℝ* ^ [n, n]) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).exp) ≈
    (A : ℝ* ^ [n, n]).exp ⊙ (𝔐 : ℝ* ^ [n, n]) := by
-- proof
  intro i j
  have hmask : (𝔐 : ℝ* ^ [n, n]) i j = ((𝔐 i j).toNat : ℝ*) := by
    simp only [Matrix.of_apply]
  simp only [Matrix.exp, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_scalar_apply,
    Matrix.hadamard_apply]
  rw [hmask]
  cases 𝔐 i j
  ·
    simpa using XEqExpAdd_NegInfty0 (A i j)
  ·
    simp


-- created on 2023-06-18
-- updated on 2026-12-13
