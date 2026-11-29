import Lemma.Rat.LeDivS.of.Le.Gt_0
import Lemma.Nat.LeMulS.of.Gt_0.Le
import Lemma.Nat.EqDivMul.of.Ne_0
import Lemma.Nat.LtMulS.of.Gt_0.Lt
import Lemma.Nat.Ne.of.Gt
import Lemma.Rat.EqMul_Div.of.Ne_0
import Lemma.Rat.LtDivS.of.Lt.Gt_0
open Rat Nat


/--
attribute generated:
- [path](?lemma=Rat.LeDiv.is.Le_Mul.of.Gt_0)
- [comm](?lemma=Rat.LeDiv.is.Le_Mul.of.Gt_0)
- [mp](?lemma=Rat.LeDiv.is.Le_Mul.of.Gt_0)
- [mpr](?lemma=Rat.LeDiv.is.Le_Mul.of.Gt_0)
- [mp.comm](?lemma=Rat.LeDiv.is.Le_Mul.of.Gt_0)
- [mpr.comm](?lemma=Rat.LeDiv.is.Le_Mul.of.Gt_0)
- [comm.is](?lemma=Rat.LeDiv.is.Le_Mul.of.Gt_0)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  {x : α}
-- given
  (h : x > 0)
  (y k : α) :
-- imply
  y / x ≤ k ↔ y ≤ x * k := by
-- proof
  constructor <;>
    intro h_le
  ·
    have := LeMulS.of.Gt_0.Le h h_le
    rwa [EqMul_Div.of.Ne_0] at this
    apply Ne.of.Gt h
  ·
    have := LeDivS.of.Le.Gt_0 h_le h
    rwa [EqDivMul.of.Ne_0.left] at this
    apply Ne.of.Gt h


-- created on 2025-12-11
