import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f : α}
  {g : β}
-- given
  (h : g ≍ f) :
-- imply
  f ≍ g :=
-- proof
  h.symm

@[path]
private lemma Symm
  {f : α}
  {g : β}
-- given
  (h : g ≍ f) :
-- imply
  f ≍ g :=
-- proof
  h.symm


-- created on 2025-07-15
-- updated on 2026-12-14
