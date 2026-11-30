module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Rat.LeDivS.of.Le.Ge_0
public import Lemma.Rat.EqDiv0_0
open Rat
public section


@[path]
private lemma main
  [GroupWithZero α]
  [PartialOrder α]
  [ZeroLEOneClass α]
  [PosMulReflectLT α]
  [MulPosStrictMono α]
  {a b : α}
-- given
  (h₀ : a ≥ 0)
  (h₁ : b ≥ 0) :
-- imply
  a / b ≥ 0 := by
-- proof
  have h := GeDivS.of.Ge.Ge_0 h₀ h₁
  simp only [EqDiv0_0] at h
  assumption


-- created on 2025-01-14
-- updated on 2026-11-29
