import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
-- given
  (h : p ↔ q) :
-- imply
  (p → q) ∧ (q → p) :=
-- proof
  ⟨h.mp, h.mpr⟩


-- created on 2018-01-23
