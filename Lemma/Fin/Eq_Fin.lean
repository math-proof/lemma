module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (i : Fin n) :
-- imply
  i = ⟨i.val, i.isLt⟩ := by
-- proof
  simp


-- created on 2025-07-14
-- updated on 2026-11-29
