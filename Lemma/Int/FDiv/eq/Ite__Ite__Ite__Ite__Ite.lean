import Lemma.Bool.BFn_Ite.is.Imp.Imp
import Lemma.Int.FDiv.eq.Div.Ge_0
import Lemma.Bool.NotAnd.is.OrNotS
import Lemma.Nat.NotLe.is.Gt
import Lemma.Bool.Eq_Ite.Eq.NotAnd
import Lemma.Bool.IffAndSAnd
import Lemma.Nat.Gt.Lt.is.False
import Lemma.Bool.Iff_True
import Lemma.Nat.Eq.is.False.of.Lt
import Lemma.Nat.Gt.is.False.of.Lt
import Lemma.Nat.Sub.eq.AddNeg
import Lemma.Int.SubNeg
import Lemma.Int.FDiv.eq.IteGt_0Sub_1NegDivNeg.Lt_0
import Lemma.Int.FDiv.eq.IteEq_0_Ite_SubNegDivSubNeg_1.Lt_0
open Bool Int Nat


@[path]
private lemma main
  {n d : ℤ} :
-- imply
  n // d =
    if n ≥ 0 ∧ d ≥ 0 then
      n / d
    else if n > 0 ∧ d < 0 then
      (-((n - 1) / -d + 1))
    else if n < 0 ∧ d = 0 then
      0
    else if n < 0 ∧ d > 0 then
      (-((-n - 1) / d + 1))
    else
      (-n / -d) := by
-- proof
  rw [BFn_Ite.is.Imp.Imp (R := Eq)]
  constructor
  ·
    intro ⟨_, h⟩
    apply FDiv.eq.Div.Ge_0 (n := n) h
  ·
    intro h
    rw [NotAnd.is.OrNotS] at h
    repeat rw [NotLe.is.Gt] at h
    cases h with
    | inl h_neg =>
      apply Eq_Ite.Eq.NotAnd h_neg
      rw [IffAndSAnd]
      rw [Gt.Lt.is.False]
      simp
      have := Iff_True h_neg
      simp [this]
      rw [Add_Neg.eq.Sub]
      rw [SubNeg.comm]
      apply FDiv.eq.IteEq_0_Ite_SubNegDivSubNeg_1.Lt_0 h_neg
    | inr h_neg =>
      have := Iff_True h_neg
      simp [this]
      have := Eq.is.False.of.Lt h_neg
      simp [this]
      have := Gt.is.False.of.Lt h_neg
      simp [this]
      rw [AddNeg.eq.Sub]
      apply FDiv.eq.IteGt_0Sub_1NegDivNeg.Lt_0 h_neg


-- created on 2025-03-21
-- updated on 2026-12-30
