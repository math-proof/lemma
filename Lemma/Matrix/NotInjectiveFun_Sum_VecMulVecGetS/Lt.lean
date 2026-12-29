import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/--
With more tokens than key features, two different value histories give the same
linear attention state for any fixed keys. The key sum is independent of the values.
This concerns recovery of the history, without any assumption on prediction quality.
-/
@[path]
private lemma main
  [CommSemiring α]
  [StrongRankCondition α]
  [NeZero (p : ℕ)]
  {n r : ℕ}
-- given
  (h : r < n)
  (K : α ^ (n × r)) :
-- imply
  ¬ Function.Injective (fun V : α ^ (n × p) => Kᵀ * V) := by
-- proof
  intro hinj
  change Function.Injective (mulLeftLinearMap (Fin p) α Kᵀ) at hinj
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_matrix] at hd
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right h (NeZero.pos p))) hd


-- created on 2026-12-25
-- updated on 2026-12-27
