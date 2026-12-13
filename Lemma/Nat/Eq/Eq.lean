import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {a b : α}
-- given
  (h : b = a) :
-- imply
  a = b :=
-- proof
  h.symm

@[path]
private lemma eq_coe_of_eq
  [Coe α β]
  {x y : α}
-- given
  (h : x = y) :
-- imply
  (x : β) = (y : β) := by
-- proof
  rw [h]

@[path]
private lemma swap
  {F G : α → α → β}
-- given
  (h : ∀ x y, F x y = G x y) :
-- imply
  ∀ x y, F y x = G y x :=
-- proof
  fun x y => h y x


-- created on 2019-03-29
-- updated on 2026-12-14
