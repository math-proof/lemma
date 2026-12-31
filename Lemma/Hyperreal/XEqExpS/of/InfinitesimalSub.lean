import Lemma.Hyperreal.Infinite.is.InfiniteSub.NotInfinite
import Lemma.Hyperreal.Imp_NegInfty.is.Imp_NegInfty
import Lemma.Hyperreal.InfiniteNeg.is.InfinitesimalExp
import Lemma.Hyperreal.InfinitePos.is.InfiniteExp
import Lemma.Hyperreal.Imp_PlusInfty.is.Imp_PlusInfty
import Lemma.Hyperreal.Ne_0.NotInfinitesimal
import Lemma.Hyperreal.XEq.InfinitesimalSub
import Lemma.Hyperreal.StdPartExp.eq.ExpStdPart.NotInfinite
import Lemma.Real.ExpSub.eq.DivExpS
open Hyperreal Real Rat


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_sub : (a - b) → 0) :
-- imply
  a.exp ≈ b.exp := by
-- proof
  have h := XEq.InfinitesimalSub h_sub
  apply XEq.of.OrAndS
  if h_a_neg : a → -∞ then
    have h_a_exp := InfinitesimalExp.of.InfiniteNeg h_a_neg
    simp [h_a_exp]
    have h := OrAndS.of.XEq h
    have ⟨h_a, h_a_neg⟩ := Infinite.InfiniteNeg.Lt_0 h_a_neg
    simp [NotInfinitesimal.Infinite h_a] at h
    have ⟨h, h_b_eps⟩ := h
    have h_st := EqStdPart h
    if h_b_neg : b → -∞ then
      have h_b_exp := InfinitesimalExp.of.InfiniteNeg h_b_neg
      simp [h_b_exp]
    else if h_b_pos : b → +∞ then
      have ⟨h_b, h_b_neg⟩ := Infinite.InfinitePos.Gt_0 h_b_pos
      have h_ab := Gt0Div.of.Lt_0.Gt_0 h_a_neg h_b_neg
      have := LeStdPart_0.Le_0 (by linarith) (x := a / b)
      linarith
    else
      have h_b_inf := NotInfinite.of.NotInfinitePos.NotInfiniteNeg ⟨h_b_pos, h_b_neg⟩
      have : NeZero b := ⟨Ne_0.NotInfinitesimal (not_lt.mpr h_b_eps)⟩
      have := InfiniteDiv.Infinite.NotInfinite h_a h_b_inf
      have := EqStdPart_0 this
      linarith
  else if h_b_neg : b → -∞ then
    exact False.elim (NotImp_NegInfty.of.NotImp_NegInfty h.symm h_b_neg.left h_a_neg h_b_neg.right)
  else
    have h_a_exp := NotInfinitesimalExp.of.NotInfiniteNeg h_a_neg
    have h_b_exp := NotInfinitesimalExp.of.NotInfiniteNeg h_b_neg
    simp [h_a_exp, h_b_exp]
    rw [show exp a / exp b = exp (a - b) from DivExpS.eq.ExpSub a b]
    if h_a_pos : a → +∞ then
      have h_b_pos := Imp_PlusInfty.of.Imp_PlusInfty h h_a_pos
      have h_eps := OrAndS.of.XEq h
      have h_a := NotInfinitesimal.NotFunctionNot_PlusInfty h_a_pos
      have h_b := NotInfinitesimal.NotFunctionNot_PlusInfty h_b_pos
      simp [h_a, h_b] at h_eps
      have h_st := EqStdPart h_eps
      apply InfinitesimalSub.EqStdPart.NotInfinite
      ·
        apply NotInfiniteExp.of.NotInfinitePos
        exact FunctionNot_PlusInfty.Infinitesimal h_sub
      ·
        rw [StdPartExp.eq.ExpStdPart.NotInfinite]
        ·
          simp [Real.exp_zero, EqSt_0.of.Infinitesimal h_sub]
        ·
          exact NotInfinite.Infinitesimal h_sub
    else if h_b_pos : b → +∞ then
      have h_a := NotInfinite.of.NotInfinitePos.NotInfiniteNeg ⟨h_a_pos, h_a_neg⟩
      have h_b := Infinite.of.InfinitePos h_b_pos
      have h_sub := InfiniteSub.Infinite.NotInfinite h_a h_b
      have h_sub := NotInfinitesimal.Infinite h_sub
      contradiction
    else
      apply InfinitesimalSub.EqStdPart.NotInfinite
      .
        apply NotInfiniteExp.of.NotInfinitePos
        apply FunctionNot_PlusInfty.Infinitesimal h_sub
      .
        rw [StdPartExp.eq.ExpStdPart.NotInfinite]
        .
          simp [EqSt_0.of.Infinitesimal h_sub]
        .
          apply NotInfiniteSub.NotInfinite.NotInfinite
          .
            exact NotInfinite.of.NotInfinitePos.NotInfiniteNeg ⟨h_a_pos, h_a_neg⟩
          .
            exact NotInfinite.of.NotInfinitePos.NotInfiniteNeg ⟨h_b_pos, h_b_neg⟩


-- created on 2025-12-24
-- updated on 2026-12-30
