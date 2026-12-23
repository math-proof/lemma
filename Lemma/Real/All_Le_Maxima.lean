import Syntax.Order.Sup
import Syntax.Order.ExprWithLimits
import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {S : Set ℝ}
  {f : ℝ → ℝ}
-- given
  (h₀ : sup[z | z ∈ S] f z < ∞) :
-- imply
  ∀ x ∈ S, f x ≤ Maxima S f := by
-- proof
  exact fun x hx => le_csSup h₀ (Set.mem_image_of_mem f hx)


-- created on 2023-03-28
