module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  [Zero M]
  (e : A ≃ B)
  (d : Finsupp B M) :
-- imply
  Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm d) = d := by
-- proof
  ext b
  simp [Finsupp.equivMapDomain_apply]


-- created on 2026-10-21
-- updated on 2026-11-29
