module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
open Module
public section


@[path]
private lemma main
  [DivisionRing F]
  [AddCommGroup V]
  [Module F V]
  [FiniteDimensional F V]
  {W W' : Submodule F V}
-- given
  (hdim : finrank F W + finrank F W' = finrank F V)
  (hinter : W ⊓ W' = ⊥) :
-- imply
  W ⊔ W' = ⊤ := by
-- proof
  apply Submodule.eq_top_of_disjoint W W' (le_of_eq hdim.symm) (disjoint_iff.mpr hinter)


-- created on 2026-10-23
-- updated on 2026-11-29
