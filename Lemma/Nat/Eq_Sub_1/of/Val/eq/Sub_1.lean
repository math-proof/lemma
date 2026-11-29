module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {i : Fin n}
-- given
  (h : i.val = n - 1) :
-- imply
  i = ⟨n - 1, by linarith [i.isLt]⟩ := by
-- proof
  apply Fin.eq_of_val_eq
  apply h


-- created on 2025-06-17
-- updated on 2026-11-29
