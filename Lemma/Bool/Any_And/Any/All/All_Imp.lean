import Lemma.Bool.Function.All
import Lemma.Bool.Imp.Imp
import Syntax.Logic.Quantifier.ExistsInWhere
open Bool


@[path]
private lemma main
  {p q p' q' : α → Prop}
-- given
  (h₀ : ∀ x, q' x → q x)
  (h₁ : ∀ x | q x, p x)
  (h₂ : ∃ x | q' x, p' x) :
-- imply
  ∃ x | q' x, p x ∧ p' x := by
-- proof
  let ⟨x, h_q', h_p'⟩ := h₂
  have := h₁ x
  have h_p := (Imp.Imp (h₀ x) this) h_q'
  use x


-- created on 2018-03-26
-- updated on 2026-12-15
