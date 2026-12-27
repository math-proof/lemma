module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
public import Instance.LT.Nat
public import Instance.DecidableRel.Le
public import Lemma.Nat.EqRecurseNat0
open Chapter2.Nat Nat
public section


/--
[Nat.zero_add](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private lemma main
  {m: Chapter2.Nat} :
-- imply
  0 + m = m :=
-- proof
  EqRecurseNat0 (f := fun _ sum ↦ sum++)


-- created on 2026-10-22
-- updated on 2026-11-30
