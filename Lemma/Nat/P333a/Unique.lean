module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_1_api
public import Theorem.Analysis.Tools.ExistsUnique.Part2
public import Notation.Analysis.Section_3_3
public import Abbrev.Set.FunctionNatS
public import Abbrev.Function.Prop
public import Abbrev.Chapter3.Type
public import Abbrev.Chapter3.FunctionFin3Brace_4
public import Abbrev.Chapter3.FunctionFin2Brace_34
public import Abbrev.Chapter3.FunctionFin3Brace_45
public import Abbrev.Function.Function.Subset
public import Abbrev.Function.Function.Set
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
