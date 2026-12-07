module
public import Lemma.Nat.LtMulS.of.Lt.Gt_0
public import Lemma.Rat.Div.eq.Mul_Inv
public import Lemma.Rat.GtInv_0.is.Gt_0
open Nat Rat


/--
attribute generated:
- [path](?lemma=Rat.LtDivS.of.Lt.Gt_0)
- [comm 2](?lemma=Rat.GtDivS.of.Gt.Gt_0)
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
  (h₀ : a < b)
  (h₁ : x > 0) :
-- imply
  a / x < b / x := by
-- proof
  have h₂ := GtInv_0.of.Gt_0 h₁
  have h₃ := LtMulS.of.Lt.Gt_0 h₀ h₂
  repeat rw [Mul_Inv.eq.Div] at h₃
  assumption


-- created on 2024-11-25
-- updated on 2026-12-07
