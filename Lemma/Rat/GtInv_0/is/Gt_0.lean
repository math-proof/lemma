module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Rat.GtInv_0.is.Gt_0)
- [comm](?lemma=Rat.Gt_0.is.GtInv_0)
- [mp](?lemma=Rat.Gt_0.of.GtInv_0)
- [mpr](?lemma=Rat.GtInv_0.of.Gt_0)

This lemma establishes that in a group with zero `α` equipped with a partial order and satisfying `ZeroLEOneClass` and `PosMulReflectLT`, the inverse of an element `x` is positive if and only if `x` itself is positive.
It serves as a simplification rule to handle inequalities involving inverses in ordered algebraic structures.
-/
@[path, comm, mp, mpr]
private lemma main
  [GroupWithZero α]
  [PartialOrder α]
  [ZeroLEOneClass α]
  [PosMulReflectLT α]
  {x : α} :
-- imply
  x⁻¹ > 0 ↔ x > 0 :=
-- proof
  inv_pos


-- created on 2024-11-25
-- updated on 2026-12-07
