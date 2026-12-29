import Syntax.Term.Pow_Prod
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Real.GtAddElu_10
open Real
open scoped Matrix


/--
The shifted ELU feature map with unit shape parameter gives a strictly positive
causal attention denominator. The prefix contains the query position itself.
-/
@[path]
private lemma main
  [NeZero (r : ℕ)]
  {n : ℕ}
-- given
  (i : Fin n)
  (q : Fin r → ℝ)
  (K : ℝ ^ (n × r)) :
-- imply
  let φ := fun x : ℝ => x.elu + 1
  0 < ∑ j ∈ Finset.Iic i, (φ ∘ q) ⬝ᵥ (φ ∘ K[j]) := by
-- proof
  intro φ
  apply Finset.sum_pos _ ⟨i, Finset.mem_Iic.mpr le_rfl⟩
  intro j _
  exact Finset.sum_pos (fun a _ => mul_pos (GtAddElu_10 (x := q[a])) (GtAddElu_10 (x := K[j][a]))) Finset.univ_nonempty


-- created on 2026-12-25
