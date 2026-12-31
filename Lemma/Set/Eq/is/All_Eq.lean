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
public import Lemma.Set.Eq.is.P
open Chapter3.Function Set
public section


/--
[Function.eq_iff](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y: Chapter3.Set}
  {f g: Chapter3.Function X Y} :
-- imply
  f = g ↔ ∀ x: X, f x = g x := by
-- proof
    constructor <;> intro h
    ·
      simp [h]
    ext x y; constructor <;> intros
    ·
      rwa [←Eq.is.P, ←h x, Eq.is.P]
    rwa [←Eq.is.P, h x, Eq.is.P]


-- created on 2026-10-22
-- updated on 2026-11-30
