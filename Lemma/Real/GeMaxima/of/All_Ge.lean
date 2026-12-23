import Syntax.Order.Sup
import Syntax.Order.ExprWithLimits
import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {S : Set ℝ}
  {f : ℝ → ℝ}
  {m : ℝ}
-- given
  (h₀ : S.Nonempty)
  (h₁ : sup[z | z ∈ S] f z < ∞)
  (h : ∀ x ∈ S, f x ≥ m) :
-- imply
  Maxima S f ≥ m := by
-- proof
  obtain ⟨x, hx⟩ := h₀
  exact le_trans (h x hx) (le_csSup h₁ (Set.mem_image_of_mem f hx))


-- created on 2023-03-25
