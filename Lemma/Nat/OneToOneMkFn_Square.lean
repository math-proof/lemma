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
public import Lemma.Set.One_to_one.is.All_RightarrowEqS
public import Lemma.Set.EqMk_fnFunction
public import Lemma.Set.Eq.is.P
open Chapter3.SetTheory Chapter3.SetTheory.Set Set
public section


/--
[SetTheory.Set.f_3_3_18_one_to_one](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  :
-- imply
  (Chapter3.Function.mk_fn (fun (n:Chapter3.Nat) ↦ ((n^2:ℕ):Chapter3.Nat))).one_to_one := by
-- proof
    rw [One_to_one.is.All_RightarrowEqS]
    intro _ _ h
    simpa [Eq.is.P, EqMk_fnFunction] using h


-- created on 2026-10-22
-- updated on 2026-11-30
