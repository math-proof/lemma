import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Decidable p]
  [Decidable q]
-- given
  (h : p → q) :
-- imply
  Bool.toNat p = Bool.toNat p * Bool.toNat q := by
-- proof
  if hp : p then
    have hq : q := h hp
    simp [hp, hq]
  else
    simp [hp]


-- created on 2018-01-27
-- updated on 2026-12-14
