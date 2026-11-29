module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {a : Fin n}
-- given
  (h : a.val = b) :
-- imply
  a = ⟨b, by simp_all [← h]⟩ := by
-- proof
  ext
  apply h


-- created on 2025-06-20
-- updated on 2026-11-29
