module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Set.In_IocDivS.of.In_Ioc.Gt_0
public import Lemma.Rat.EqDiv0_0
public import Lemma.Rat.Div.eq.One.of.Gt_0
public import Lemma.Rat.EqCeil_1.of.In_Ioc0'1
open Set Rat
public section


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {a b : α}
-- given
  (h₀ : b > 0)
  (h₁ : a ∈ Ioc 0 b) :
-- imply
  ⌈a / b⌉ = 1 := by
-- proof
  have := In_IocDivS.of.In_Ioc.Gt_0 h₀ h₁
  simp only [EqDiv0_0] at this
  simp only [Div.eq.One.of.Gt_0 h₀] at this
  apply EqCeil_1.of.In_Ioc0'1 this


-- created on 2025-05-04
-- updated on 2026-11-30
