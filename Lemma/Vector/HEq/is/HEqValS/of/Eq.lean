import Initialize.Tactic.Attr.Basic
import Def.Data.Vector.Basic


/--
attribute generated:
- [path](?lemma=Vector.HEq.is.HEqValS.of.Eq)
- [comm](?lemma=Vector.HEq.is.HEqValS.of.Eq)
- [mp](?lemma=Vector.HEq.is.HEqValS.of.Eq)
- [mpr](?lemma=Vector.HEq.is.HEqValS.of.Eq)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (h : n = m)
  (a : List.Vector α n)
  (b : List.Vector α m) :
-- imply
  HEq a b ↔ HEq a.val b.val := by
-- proof
  apply Subtype.heq_iff_coe_heq
  .
    rfl
  .
    rw [h]

@[path, comm, mp, mpr]
private lemma Fun
-- given
  (h : n = m)
  (a : Fin n → α)
  (b : Fin m → α) :
-- imply
  HEq a b ↔ HEq a.val b.val := by
-- proof
  subst h
  simp [Function.val, List.ofFn_inj]


-- created on 2025-08-02
-- updated on 2026-11-29
