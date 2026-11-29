import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Cond.is.Bool.eq.One)
- [comm](?lemma=Bool.Cond.is.Bool.eq.One)
- [mp](?lemma=Bool.Cond.is.Bool.eq.One)
- [mpr](?lemma=Bool.Cond.is.Bool.eq.One)
-/
@[path, comm, mp, mpr]
private lemma main
  [Decidable p] :
-- imply
  p ↔ Bool.toNat p = 1 := by
-- proof
  grind


-- created on 2025-04-20
-- updated on 2026-10-26
