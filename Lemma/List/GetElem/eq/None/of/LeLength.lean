module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length ≤ i) :
-- imply
  s[i]? = none := by
-- proof
  simp [h]


-- created on 2025-05-10
-- updated on 2026-11-29
