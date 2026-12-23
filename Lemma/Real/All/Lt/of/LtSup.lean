import Syntax.Order.Sup
import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {S : Set ℝ}
  {f : ℝ → ℝ}
  {M : ℝ}
-- given
  (h₁ : sup[z | z ∈ S] f z < ∞)
  (h : sSup (f '' S) < M) :
-- imply
  ∀ x ∈ S, f x < M := by
-- proof
  intro x hx
  exact lt_of_le_of_lt (le_csSup h₁ (Set.mem_image_of_mem f hx)) h


-- created on 2020-01-15
