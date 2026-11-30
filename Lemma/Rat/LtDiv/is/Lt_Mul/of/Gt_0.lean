module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Rat.EqMul_Div.of.Ne_0
public import Lemma.Nat.LtMulS.of.Gt_0.Lt
public import Theorem.Rat.LtDivS.of.Lt.Gt_0
public import Theorem.Nat.EqDivMul.of.Ne_0
public import Lemma.Nat.Ne.of.Gt
open Nat Rat
public section


/--
attribute generated:
- [path](?lemma=Rat.LtDiv.is.Lt_Mul.of.Gt_0)
- [comm](?lemma=Rat.LtDiv.is.Lt_Mul.of.Gt_0)
- [mp](?lemma=Rat.LtDiv.is.Lt_Mul.of.Gt_0)
- [mpr](?lemma=Rat.LtDiv.is.Lt_Mul.of.Gt_0)
- [mp.comm](?lemma=Rat.LtDiv.is.Lt_Mul.of.Gt_0)
- [mpr.comm](?lemma=Rat.LtDiv.is.Lt_Mul.of.Gt_0)
- [comm.is](?lemma=Rat.LtDiv.is.Lt_Mul.of.Gt_0)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  {x : α}
-- given
  (h : x > 0)
  (y k : α):
-- imply
  y / x < k ↔ y < x * k := by
-- proof
  constructor <;>
    intro h_lt
  .
    have := LtMulS.of.Gt_0.Lt h h_lt
    rwa [EqMul_Div.of.Ne_0] at this
    apply Ne.of.Gt h
  .
    have := LtDivS.of.Lt.Gt_0 h_lt h
    rwa [EqDivMul.of.Ne_0.left] at this
    apply Ne.of.Gt h


-- created on 2025-07-06
-- updated on 2026-11-30
