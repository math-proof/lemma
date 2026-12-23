import Syntax.Order.Sup
import Syntax.Order.ExprWithLimits
import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {M : ℝ}
  {S : Set ℝ}
  {f : ℝ → ℝ}
-- given
  (h₀ : sup[z | z ∈ S] f z < ∞)
  (h : M = Maxima S f) :
-- imply
  ∀ x ∈ S, M ≥ f x := by
-- proof
  intro x hx
  rw [h]
  exact le_csSup h₀ (Set.mem_image_of_mem f hx)


-- created on 2019-01-14
