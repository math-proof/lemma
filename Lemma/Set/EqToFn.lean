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

open Chapter3 hiding Nat Set
open Chapter3.Function


/--
[Function.to_fn_eval](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [SetTheory]
  {X Y: Chapter3.Set}
  {f: Function X Y}
  {x:X} :
-- imply
  f.to_fn x = f x :=
-- proof
  rfl


-- created on 2026-10-22
-- updated on 2026-10-26
