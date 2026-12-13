import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p : Prop} [Decidable p]
  {a b c : α}
-- given
  (h₀ : p)
  (h₁ : (if p then a else b) = c) :
-- imply
  a = c := by
-- proof
  rwa [ite_eq_left h₀] at h₁


-- created on 2018-01-19
-- updated on 2026-12-13
