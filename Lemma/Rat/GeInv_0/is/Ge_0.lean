module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Rat.GeInv_0.is.Ge_0)
- [comm](?lemma=Rat.Ge_0.is.GeInv_0)
- [mp](?lemma=Rat.Ge_0.of.GeInv_0)
- [mpr](?lemma=Rat.GeInv_0.of.Ge_0)
-/
@[path, comm, mp, mpr]
private lemma main
  [GroupWithZero α]
  [PartialOrder α]
  [ZeroLEOneClass α]
  [PosMulReflectLT α]
-- given
  (a : α) :
-- imply
  a⁻¹ ≥ 0 ↔ a ≥ 0 :=
-- proof
  inv_nonneg


-- created on 2025-01-14
-- updated on 2026-12-06
