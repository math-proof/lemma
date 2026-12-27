import Initialize.Tactic.Attr.Basic
open Filter (Tendsto)


@[path]
private lemma main
  {f : α → β}
  {a : Filter α}
  {b b' : Filter β}
-- given
  (h₀ : b = b')
  (h₁ : Tendsto f a b) :
-- imply
  Tendsto f a b' := by
-- proof
  simpa only [h₀] using h₁


-- created on 2026-09-18
-- updated on 2026-12-17
