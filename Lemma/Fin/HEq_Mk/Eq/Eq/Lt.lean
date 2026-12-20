import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
-- given
  (h : i < n)
  (h_n : n = n')
  (h_i : i = i') :
-- imply
  have h' : i' < n' := by simp_all
  (Fin.mk i h) ≍ (Fin.mk i' h') := by
-- proof
  subst h_n
  subst h_i
  rfl


-- created on 2025-07-17
-- updated on 2026-12-20
