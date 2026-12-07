module
public import Lemma.Nat.EqAddSub.of.Ge
public import Lemma.Nat.Gt.of.Ge.Gt
open Nat


/--
attribute generated:
- [path](?lemma=Nat.LtSub_1.of.Le.Gt_0)
- [comm 2](?lemma=Nat.Gt_Sub_1.of.Ge.Gt_0)
-/
@[path, comm 2]
private lemma main
  {x y : ℕ}
-- given
  (h₀ : y > 0)
  (h₁ : x ≤ y) :
-- imply
  x - 1 < y := by
-- proof
  apply Nat.lt_of_le_sub_one h₀
  apply Nat.le_of_succ_le_succ
  simp
  exact h₁.trans_eq (EqAddSub.of.Ge (Nat.succ_le_of_lt h₀)).symm

/--
attribute generated:
- [path](?lemma=Nat.LtSub_1.of.Le.Gt_0.left)
-/
@[path, comm 2]
private lemma left
  {x y : ℕ}
-- given
  (h₀ : x > 0)
  (h₁ : x ≤ y) :
-- imply
  x - 1 < y :=
-- proof
  main (Gt.of.Ge.Gt h₁ h₀) h₁


-- created on 2025-05-03
-- updated on 2026-12-07
