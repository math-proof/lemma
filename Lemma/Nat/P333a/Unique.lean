module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
open Chapter3.SetTheory Chapter3.SetTheory.Set
public section


/--
[Chapter3.SetTheory.Set.P_3_3_3a_existsUnique](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {x: Chapter3.Nat} :
-- imply
  ∃! y: Chapter3.Nat, Chapter3.P_3_3_3a x y := by
-- proof
    apply ExistsUnique.intro ((x+1:ℕ):Chapter3.Nat)
    ·
      simp [Chapter3.P_3_3_3a]
    intro y h
    apply (nat_equiv_symm_inj y (((x + 1 : ℕ) : Chapter3.Nat))).mp
    simpa [Chapter3.P_3_3_3a, nat_equiv_coe_of_coe] using h


-- created on 2026-10-22
-- updated on 2026-11-30
