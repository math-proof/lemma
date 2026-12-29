import Def.Matrix.Matrix
import Def.Data.Vector.Functions
import Instance.Analysis.SpecialFunctions.Exponential
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Mathlib.LinearAlgebra.Matrix.Hadamard
open Matrix
open scoped Matrix


/--
AFT-simple from Zhai et al., [An Attention Free Transformer](https://arxiv.org/pdf/2105.14103):
with no learned position bias, the sigmoid-gated query multiplies a global pool of
the channel-wise softmax of the keys against the values. The same pool is the
column sum of that Hadamard product.
-/
@[path]
private lemma main
  {T d : ℕ}
-- given
  (Q K V : ℝ ^ (T × d)) :
-- imply
  ([t < T] (Q[t].sigmoid * ∑ i : Fin T, (K.softmax₀ ⊙ V)[i]) : ℝ ^ (T × d)) =
    Q.sigmoid * (K.softmax₀ ⊙ V).sum := by
-- proof
  ext t c
  simp only [Matrix.of_apply, Pi.mul_apply, GetElem.getElem, Function.sigmoid]
  congr 1
  let M : Fin T → Fin d → ℝ := K.softmax₀ ⊙ V
  change (∑ i, M i) c = (∑ᶠ (a : Fin T), M a) c
  rw [show (∑ i, M i) c = ∑ i, M i c by simp [Finset.sum_apply],
    show (∑ᶠ (a : Fin T), M a) c = ∑ a, M a c by
      simp [finsum_eq_sum_of_fintype, Finset.sum_apply]]


-- created on 2023-09-15
-- updated on 2026-12-24
