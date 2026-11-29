module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : i ≥ j) :
-- imply
  (s.take i).take j = s.take j := by
-- proof
  rw [List.take_take]
  simp [h]


-- created on 2025-06-14
-- updated on 2026-11-29
