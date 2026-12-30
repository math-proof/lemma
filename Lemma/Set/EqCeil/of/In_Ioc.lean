module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Int.EqCeil.is.Lt.et.Le
public import Lemma.Set.Lt.of.In_Ioc
public import Lemma.Set.Le.of.In_Ioc
open Set Int
public section


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {z : ℤ}
  {x : α}
-- given
  (h : x ∈ Ioc (z - 1 : α) z) :
-- imply
  ⌈x⌉ = z := by
-- proof
  apply EqCeil.of.Lt.et.Le
  ·
    exact Lt.of.In_Ioc h
  ·
    exact Le.of.In_Ioc h


-- created on 2018-10-23
-- updated on 2026-12-30
