import Lemma.Int.FDiv.eq.Ite__Ite__Ite__Ite__Ite
import Lemma.Nat.Lt.is.False.of.Gt
import Lemma.Nat.Ge.is.True.of.Gt
import Lemma.Nat.Eq.is.False.of.Gt
import Lemma.Int.LeMulDiv.Ge_0
import Lemma.Int.NegMul.eq.MulNeg
import Lemma.Int.LeNeg.of.Ge_Neg
import Lemma.Int.GeMulAdd_DivSub_1.Gt_0
open Bool Int Nat


@[path]
private lemma main
  {d : ℤ}
-- given
  (h : d > 0)
  (n : ℤ) :
-- imply
  n // d * d ≤ n := by
-- proof
  rw [FDiv.eq.Ite__Ite__Ite__Ite__Ite]
  have := Iff_True h
  simp [this]
  have := Lt.is.False.of.Gt h
  simp [this]
  have := Ge.is.True.of.Gt h
  simp [this]
  have := Eq.is.False.of.Gt h
  simp [this]
  rw [Add_Neg.eq.Sub]
  split_ifs with h' h''
  ·
    apply LeMulDiv.Ge_0 h' d
  ·
    rw [SubNeg.eq.NegAdd]
    rw [MulNeg.eq.NegMul]
    apply LeNeg.of.Ge_Neg
    apply GeMulAdd_DivSub_1.Gt_0 h
  ·
    linarith [h', h'']


-- created on 2025-03-29
-- updated on 2026-12-31
