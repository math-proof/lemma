import Instance.OuterProduct.Function.Function.Matrix
import Notation.Infixl.OuterProduct
import Syntax.Term.Pow_Prod
import Theorem.Matrix.EqGet.Type
open Matrix
open scoped Matrix


/--
Summing the outer products of corresponding rows gives the transpose of the
first matrix times the second. Applied to a prefix of feature keys and values,
this computes the memory in equation (14) of
[Linear Attention, part 1](http://myhz0606.com/article/linear_attention_p1).
-/
@[path]
private lemma main
  [AddCommMonoid α]
  [Mul α]
  {n r p : ℕ}
-- given
  (K : α ^ (n × r))
  (V : α ^ (n × p)) :
-- imply
  (∑ j : Fin n, K[j] ᵥ*ᵥ V[j]) = Kᵀ * V := by
-- proof
  ext i a
  rw [Matrix.sum_apply]
  rfl


-- created on 2026-12-25
