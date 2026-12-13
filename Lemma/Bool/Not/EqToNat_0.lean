import Initialize.Tactic.Attr.Basic


@[path]
private lemma invert
  [Decidable p]
-- given
  (h : Bool.toNat p = 0) :
-- imply
  ¬p := by
-- proof
  intro hp
  simp [hp] at h

@[path]
private lemma main
  [Decidable p]
-- given
  (h : Bool.toNat p = 0) :
-- imply
  ¬p :=
-- proof
  invert h


-- created on 2023-11-05
-- updated on 2026-12-14
