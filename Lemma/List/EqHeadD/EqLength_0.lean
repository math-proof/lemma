import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length = 0)
  (h₀ : α) :
-- imply
  s.headD h₀ = h₀ := by
-- proof
  match s with
  | .nil =>
    simp
  | .cons hd tl =>
    contradiction


-- created on 2025-05-04
-- updated on 2026-12-31
