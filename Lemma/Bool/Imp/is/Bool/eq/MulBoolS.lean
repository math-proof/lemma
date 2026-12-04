import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Imp.is.Bool.eq.MulBoolS)
- [comm](?lemma=Bool.Bool.eq.MulBoolS.is.Imp)
- [mp](?lemma=Bool.Bool.eq.MulBoolS.of.Imp)
- [mpr](?lemma=Bool.Imp.of.Bool.eq.MulBoolS)
-/
@[path, comm, mp, mpr]
private lemma main
  [Decidable p]
  [Decidable q] :
-- imply
  p → q ↔ Bool.toNat p = Bool.toNat p * Bool.toNat q := by
-- proof
  by_cases hp : p <;> by_cases hq : q <;> simp_all [Bool.toNat]


-- created on 2025-04-20
-- updated on 2026-12-04
