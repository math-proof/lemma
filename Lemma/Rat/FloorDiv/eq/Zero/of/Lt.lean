module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Int.EqFloor.is.Le.Lt
public import Lemma.Rat.Div.ge.Zero
public import Lemma.Rat.LtDiv.is.Lt_Mul.of.Gt_0
open Rat Int
public section


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
  {n k : ℕ}
-- given
  (h : k < n) :
-- imply
  ⌊(k : α) / n⌋ = 0 := by
-- proof
  apply EqFloor.of.Le.Lt
  ·
    simp [Div.ge.Zero]
  ·
    simp
    apply LtDiv.of.Lt_Mul.Gt_0
    ·
      simp
      linarith
    ·
      simpa


-- created on 2025-07-07
-- updated on 2026-11-29
