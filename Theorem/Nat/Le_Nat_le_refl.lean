module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2.Part2
public import Theorem.Nat.Eq_Add0

public section

open Chapter2 hiding Nat
open Chapter2.Nat
open Nat


/--
[Nat.le_refl](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_2.lean)
-/
@[path]
private theorem main
  {a:Chapter2.Nat} :
-- imply
  a ≤ a :=
-- proof
  ⟨0, (Eq_Add0 (n := a)).symm⟩


-- created on 2026-10-22
-- updated on 2026-11-29
