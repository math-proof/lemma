module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (h : i ≥ n) :
-- imply
  (List.range n)[i]? = none := by
-- proof
  simp [h]


-- created on 2025-05-10
-- updated on 2026-11-29
