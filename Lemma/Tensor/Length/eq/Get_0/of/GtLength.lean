module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
public import Def.Data.Tensor.Defs
open Tensor
public section


@[path]
private lemma main
-- given
  (h : s.length > n)
  (X : Tensor α s) :
-- imply
  X.length = s[0]'(Nat.zero_lt_of_lt h) :=
-- proof
  Length.eq.Get_0.of.GtLength_0 (Nat.zero_lt_of_lt h) X


-- created on 2025-06-25
-- updated on 2026-12-04
