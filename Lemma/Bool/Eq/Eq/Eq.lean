import Initialize.Tactic.Attr.Basic
open Bool


@[path]
private lemma main
  {a b : α}
  {l : α → β}
  {r : β}
-- given
  (h₀ : a = b)
  (h₁ : l a = r) :
-- imply
  l b = r :=
-- proof
  h₀ ▸ h₁

@[path]
private lemma eq_of_eq_left
  {a b : α}
  {l : β}
  {r : α → β}
-- given
  (h₀ : a = b)
  (h₁ : l = r a) :
-- imply
  l = r b :=
-- proof
  h₀ ▸ h₁

@[path]
private lemma subst
  {a b : α}
  {p q : α → β}
-- given
  (h₀ : a = b)
  (h₁ : p a = q a) :
-- imply
  p b = q b :=
-- proof
  h₀ ▸ h₁

@[path]
private lemma eq_of_common_value
  {a b : α}
  {f : α → α → α}
-- given
  (h_a : f a b = a)
  (h_b : f a b = b) :
-- imply
  a = b :=
-- proof
  h_a.symm.trans h_b


-- created on 2019-08-25
-- updated on 2026-12-14
