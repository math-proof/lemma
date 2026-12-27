module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.EqRecurseNat0
open Chapter2.Nat Nat
public section


/--
[Nat.pow_zero](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private lemma main
  {m : Chapter2.Nat} :
-- imply
  m ^ (0 : Chapter2.Nat) = 1 :=
-- proof
  EqRecurseNat0 (f := fun _ prod ↦ prod * m)


-- created on 2026-10-22
-- updated on 2026-11-29
