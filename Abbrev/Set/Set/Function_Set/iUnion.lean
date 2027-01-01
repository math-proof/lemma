module
public import Mathlib
public import Def.Analysis.Section_3_1
public import Abbrev.Set.Set.Function_Prop
public import Instance.Inter.Set
public import Instance.SDiff.Set
public import Abbrev.Set.Set.All_ImpAnd
public import Abbrev.Chapter3.Set
@[expose] public section


namespace Chapter3

/-- Indexed union -/
abbrev SetTheory.Set.iUnion [SetTheory] (I: Set) (A: I → Set) : Set :=
  union (I.replace (P := fun α S ↦ S = A α) (by intro _ _ _ ⟨h1, h2⟩; exact h1.trans h2.symm))

end Chapter3
