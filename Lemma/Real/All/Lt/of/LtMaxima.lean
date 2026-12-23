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
  (h : Maxima S f < M) :
-- imply
  ∀ x ∈ S, f x < M := by
-- proof
  exact fun x hx => lt_of_le_of_lt (le_csSup h₀ (Set.mem_image_of_mem f hx)) h


-- created on 2023-11-12
