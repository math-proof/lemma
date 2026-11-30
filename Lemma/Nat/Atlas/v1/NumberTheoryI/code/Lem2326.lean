module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.Lem2326
open GroupCohomology CategoryTheory
public section


/--
[homology_induced_vanishing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Lem2326.lean)
-/
@[path]
private lemma main
  {k : Type u}
  [CommRing k]
  {G : Type u}
  [Group G]
  [DecidableEq G]
  {A : Rep.{u, u, u} k ↥(⊥ : Subgroup G)}
  {n : ℕ} :
-- imply
  Limits.IsZero (groupHomology (Rep.ind.{u, u, u, u} (⊥ : Subgroup G).subtype A) (n + 1)) := by
-- proof
  haveI : Subsingleton ↥(⊥ : Subgroup G) := Unique.instSubsingleton
  exact (isZero_groupHomology_succ_of_subsingleton A n).of_iso
    (groupHomology.indIso (⊥ : Subgroup G) A (n + 1))


-- created on 2026-10-23
-- updated on 2026-11-30
