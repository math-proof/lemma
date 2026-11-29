import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Rat.Eq.is.EqInv)
- [comm](?lemma=Rat.Eq.is.EqInv)
- [mp](?lemma=Rat.Eq.is.EqInv)
- [mpr](?lemma=Rat.Eq.is.EqInv)
- [mp.mt](?lemma=Rat.Eq.is.EqInv)
- [mpr.mt](?lemma=Rat.Eq.is.EqInv)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  [GroupWithZero α]
-- given
  (a b : α) :
-- imply
  a = b⁻¹ ↔ a⁻¹ = b := by
-- proof
  constructor <;>
  .
    intro h
    have := congrArg (fun x => x⁻¹) h
    simp at this
    assumption


-- created on 2026-07-26
