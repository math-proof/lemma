import Syntax.Order.Sup
import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {S : Set ℝ}
  {f : ℝ → ℝ}
  {M₀ : ℝ}
-- given
  (h₀ : sup[z | z ∈ S] f z < ∞)
  (h : sSup (f '' S) < M₀) :
-- imply
  ∃ M < M₀, ∀ x ∈ S, f x < M := by
-- proof
  refine ⟨(sSup (f '' S) + M₀) / 2, by linarith, fun x hx => ?_⟩
  have := le_csSup (s := f '' S) h₀ (Set.mem_image_of_mem f hx)
  linarith


-- created on 2018-12-28
