import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Ge_Max.is.Ge.Ge)
- [comm](?lemma=Nat.Ge_Max.is.Ge.Ge)
- [mp](?lemma=Nat.Ge_Max.is.Ge.Ge)
- [mpr](?lemma=Nat.Ge_Max.is.Ge.Ge)
-/
@[path, comm, mp, mpr]
private lemma main
  [LinearOrder α]
-- given
  (x a b : α) :
-- imply
  x ≥ a ⊔ b ↔ x ≥ a ∧ x ≥ b := by
-- proof
  constructor <;>
  · 
    intros
    simp_all


-- created on 2025-09-29
