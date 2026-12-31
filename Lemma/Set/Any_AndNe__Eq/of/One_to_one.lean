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
public section


/--
[SetTheory.Set.two_to_one](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y : Chapter3.Set}
  {f : Chapter3.Function X Y}
-- given
  (h : ¬ f.one_to_one) :
-- imply
  ∃ x x' : X, x ≠ x' ∧ f x = f x' := by
-- proof
  rw [Chapter3.Function.one_to_one] at h
  aesop


-- created on 2026-10-22
-- updated on 2026-11-29
