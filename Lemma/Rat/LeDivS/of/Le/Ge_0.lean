module
public import Lemma.Rat.Div.eq.Mul_Inv
public import Lemma.Rat.GeInv_0.is.Ge_0
public import Lemma.Nat.LeMulS.of.Le.Ge_0
open Rat Nat


/--
attribute generated:
- [path](?lemma=Rat.LeDivS.of.Le.Ge_0)
- [comm 2](?lemma=Rat.GeDivS.of.Ge.Ge_0)
-/
@[path, comm 2]
private lemma main
  [GroupWithZero α]
  [PartialOrder α]
  [ZeroLEOneClass α]
  [PosMulReflectLT α]
  [MulPosStrictMono α]
  {x a b : α}
-- given
  (h₀ : a ≤ b)
  (h₁ : x ≥ 0) :
-- imply
  a / x ≤ b / x := by
-- proof
  have h₂ := GeInv_0.of.Ge_0 h₁
  have h₃ := LeMulS.of.Le.Ge_0 h₀ h₂
  repeat rw [Mul_Inv.eq.Div] at h₃
  assumption


-- created on 2025-03-01
-- updated on 2026-12-07
