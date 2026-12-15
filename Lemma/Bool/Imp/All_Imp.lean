import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {P Q : α → Prop}
-- given
  (n : α)
  (h : ∀ k, P k → Q k) :
-- imply
  P n → Q n :=
-- proof
  h n

@[path]
private lemma single_variable
  {p q : α → Prop}
-- given
  (h : ∀ x, p x → q x) :
-- imply
  ∀ x, p x → q x :=
-- proof
  h

@[path]
private lemma Comm
  {p q : α → Prop}
-- given
  (h : ∀ n, q n → p n) :
-- imply
  ∀ n, q n → p n :=
-- proof
  h

@[path]
private lemma implicit_x
  {p q : α → Prop}
  {x : α}
-- given
  (h : ∀ x, p x → q x) :
-- imply
  p x → q x :=
-- proof
  h x


-- created on 2018-12-07
-- updated on 2026-12-14
