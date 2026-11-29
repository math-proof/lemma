module
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Nat.CoeSub.eq.SubCoeS.of.Ge)
- [comm](?lemma=Nat.CoeSub.eq.SubCoeS.of.Ge)
-/
@[path, comm]
private lemma main
  [AddGroupWithOne Z]
  {a b : ℕ}
-- given
  (h : a ≥ b) :
-- imply
  ((a - b : ℕ) : Z) = a - b :=
-- proof
  Nat.cast_sub h


-- created on 2025-03-28
-- updated on 2026-11-29
