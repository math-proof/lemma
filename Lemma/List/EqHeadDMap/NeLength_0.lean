import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {s : List α}
  {h₀ : β}
  {f : α → β}
-- given
  (h : s.length ≠ 0) :
-- imply
  (s.map f).headD h₀ = f s[0] := by
-- proof
  match s with
  | .nil =>
    contradiction
  | .cons hd tl =>
    simp


-- created on 2024-07-01
-- updated on 2026-12-30
