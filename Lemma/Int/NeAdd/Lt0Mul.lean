import Lemma.Int.GeSquare_0
import Lemma.Int.LtNeg_0.Gt_0
import Lemma.Int.MulNeg.eq.NegSquare
import Lemma.Int.EqSub.is.Eq_Add
import Lemma.Nat.Lt.of.Lt.Le
open Int Nat


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  {a b : α}
-- given
  (h : 0 < a * b) :
-- imply
  a + b ≠ 0 := by
-- proof
  by_contra h'
  have h' := Eq_Sub.of.EqAdd h'
  simp at h'
  rw [h'] at h
  rw [MulNeg.eq.NegSquare] at h
  have h := LtNeg_0.Gt_0 h
  simp at h
  have h := Lt.of.Lt.Le h (GeSquare_0 (a := b))
  simp at h


-- created on 2024-11-29
-- updated on 2026-12-30
