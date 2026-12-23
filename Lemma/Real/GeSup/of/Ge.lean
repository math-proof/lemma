import Syntax.Order.Sup
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Syntax.Order.ExprWithLimits
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f g : α → ℝ}
  {S : Set α}
-- given
  (h₀ : S.Nonempty)
  (h₁ : sup[z | z ∈ S] f z < ∞)
  (h₂ : ∀ x ∈ S, g x ≤ f x) :
-- imply
  sSup (g '' S) ≤ sSup (f '' S) := by
-- proof
  apply csSup_le (h₀.image g)
  rintro _ ⟨x, hx, rfl⟩
  apply (h₂ x hx).trans
  apply le_csSup h₁
  apply Set.mem_image_of_mem
  exact hx


-- created on 2023-04-23
-- updated on 2026-10-26
