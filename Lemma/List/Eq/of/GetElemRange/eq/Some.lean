module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.GetElemRange.eq.None.of.Ge
public import Lemma.Nat.NotLt.is.Ge
public import Mathlib
open List Nat
public section


@[path]
private lemma main
  {n i j : ℕ}
-- given
  (h : (List.range n)[i]? = some j) :
-- imply
  i = j := by
-- proof
  by_cases i < n <;>
    aesop


-- created on 2025-06-02
-- updated on 2026-11-29
