module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length ≠ 0)
  (h₀ : α):
-- imply
  s.headD h₀ = s.get ⟨0, Nat.pos_of_ne_zero h⟩ := by
-- proof
  cases s with
  | nil => simp at h
  | cons hd tl => rfl


-- created on 2024-07-01
-- updated on 2026-12-30
