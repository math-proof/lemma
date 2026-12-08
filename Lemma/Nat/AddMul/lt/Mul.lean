module
public import Lemma.Nat.Le_Sub_1
public import Lemma.Nat.LeMulS.of.Le.Ge_0
public import Lemma.Nat.LeAddS.of.Le.Le
public import Lemma.Nat.Lt.of.Le_Sub_1.Gt_0
public import Lemma.Nat.MulSub.eq.SubMulS
public import Lemma.Nat.SubAdd.eq.Add_Sub.of.Ge
public import Lemma.Nat.EqAddSub.of.Ge
open Nat Int


/--
attribute generated:
- [path](?lemma=Nat.AddMul.lt.Mul)
-/
@[path]
private lemma main
-- given
  (i : Fin m)
  (j : Fin n) :
-- imply
  i * n + j < m * n := by
-- proof
  have hi := Le_Sub_1 i
  have hin := LeMulS.of.Le.Ge_0 hi (show n ≥ 0 by simp)
  have hj := Le_Sub_1 j
  have h_Le := LeAddS.of.Le.Le hin hj
  rw [MulSub.eq.SubMulS] at h_Le
  simp at h_Le
  have hi : i < m := by simp
  have hm : m > 0 := by linarith
  have hj : j < n := by simp
  have hn : n > 0 := by linarith
  rw [Add_Sub.eq.SubAdd.of.Ge (by linarith)] at h_Le
  rw [EqAddSub.of.Ge (by nlinarith)] at h_Le
  apply Lt.of.Le_Sub_1.Gt_0 (by nlinarith)
  assumption

/--
attribute generated:
- [path](?lemma=Nat.AddMul.lt.Mul.comm)
-/
@[path]
private lemma Comm
-- given
  (i : Fin m)
  (j : Fin n) :
-- imply
  i * n + j < n * m := by
-- proof
  have h := main i j
  conv_rhs at h => rw [Nat.mul_comm]
  assumption


-- created on 2025-05-07
-- updated on 2026-12-08
