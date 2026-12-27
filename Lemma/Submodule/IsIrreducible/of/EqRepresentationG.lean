module
public import Initialize.Tactic.Attr.Basic
public import Theorem.GroupTheory.BurnsidePaqb.CharacterOrthogonality
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open CategoryTheory BurnsidePaqb


/--
[simple_fdrep_of_irreducible](?lemma=Theorem.GroupTheory.BurnsidePaqb.CharacterOrthogonality)
-/
@[path]
private lemma main
  {G V : Type 0} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Finite G]
  {σ : Representation ℂ G V} [σ.IsIrreducible] :
-- imply
  Simple (FDRep.of σ) := by
-- proof
  apply simple_fdrep_of_irreducible G σ

/--
[simple_fdrep_of_irreducible](?lemma=Theorem.GroupTheory.BurnsidePaqb.CharacterOrthogonality)
-/
public abbrev eqRepresentationG_of_isIrreducible
  {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] [Finite G] (σ : Representation ℂ G V) [σ.IsIrreducible] :
  Simple (FDRep.of σ) :=
  _root_.main (σ := σ)


-- created on 2026-11-23
-- updated on 2026-12-26
