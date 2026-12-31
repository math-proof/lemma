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
public import Lemma.Set.EqMk_fnFunction
public import Lemma.Set.Eq.is.All_Eq
open Chapter3.SetTheory Chapter3.SetTheory.Set Set
public section


/--
[SetTheory.Set.f_3_3_10_eq](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  :
-- imply
  f_3_3_10a = f_3_3_10b := by
-- proof
    simp_rw [Eq.is.All_Eq, EqMk_fnFunction]
    intros; simp; ring


-- created on 2026-10-22
-- updated on 2026-11-30
