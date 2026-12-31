import Lemma.Hyperreal.InfinitesimalSub.EqStdPart.NotInfinite
import Lemma.Hyperreal.NotInfiniteDiv.InfinitesimalSubAddDivS.NotInfinitesimal
import Lemma.Hyperreal.Infinitesimal.InfinitesimalSub.Infinitesimal
import Lemma.Hyperreal.Infinitesimal.Infinitesimal.InfinitesimalSub
import Lemma.Hyperreal.Infinitesimal.InfinitesimalSubAddDivS.Infinitesimal
import Lemma.Hyperreal.XEq.is.OrAndS
import Lemma.Hyperreal.StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite
import Lemma.Rat.SubDiv.eq.DivSub.of.Ne_0
import Lemma.Real.Eq_1.of.Add_Inv.eq.Two
open Hyperreal Nat Rat Real


@[path, comm, mp, mpr]
private lemma main
-- given
  (a b : ℝ*) :
-- imply
  a ≈ b ↔ ((a - b) → 0) ∨ (a / b + b / a - 2) → 0 := by
-- proof
  rw [show (2 : ℝ*) = (2 : ℝ) by rfl]
  rw [XEq.is.OrAndS]
  constructor
  <;> intro h
  <;> obtain h | h := h
  ·
    let ⟨h_a, h_b⟩ := h
    left
    apply InfinitesimalSub.Infinitesimal.Infinitesimal h_a h_b
  ·
    let ⟨h_r, h_b⟩ := h
    right
    simp
    rw [show a / b + b / a - 2 = (a / b - 1) + (b / a - 1) by ring]
    apply InfinitesimalAdd.Infinitesimal.Infinitesimal h_r
    have h_r := EqStdPart h_r
    rw [StDiv.eq.InvStInv] at h_r
    simp at h_r
    apply InfinitesimalSub.EqStdPart.NotInfinite _ h_r
    apply NotInfinite.NeStdPart_0
    linarith
  ·
    if h_a : a → 0 then
      simp [h_a]
      if h_b : b → 0 then
        simp [h_b]
      else
        have := NotInfinitesimalSub.Infinitesimal.NotInfinitesimal h_a h_b
        contradiction
    else
      simp [h_a]
      if h_b : b → 0 then
        have := NotInfinitesimalSub.NotInfinitesimal.Infinitesimal h_a h_b
        contradiction
      else
        rw [SubDiv.eq.DivSub.of.Ne_0 (by grind)]
        refine ⟨InfinitesimalDiv.NotInfinitesimal.Infinitesimal h h_b, ?_⟩
        apply le_of_not_gt h_b
  ·
    if h_a : a → 0 then
      simp [h_a]
      if h_b : b → 0 then
        simp [h_b]
      else
        have := NotInfinitesimalSubAddDivS.NotInfinitesimal.Infinitesimal h_a h_b (d := 2)
        contradiction
    else
      simp [h_a]
      if h_b : b → 0 then
        rw [Add.comm] at h
        have := NotInfinitesimalSubAddDivS.NotInfinitesimal.Infinitesimal h_b h_a (d := 2)
        contradiction
      else
        have h_st := EqStdPart h
        rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite] at h_st
        ·
          conv_lhs at h_st =>
            arg 2
            rw [StDiv.eq.InvStInv]
          have h := Eq_1.of.Add_Inv.eq.Two h_st
          refine ⟨InfinitesimalSub.EqStdPart.NotInfinite ?_ h, ?_⟩
          .
            apply NotInfinite.NeStdPart_0
            linarith
          .
            apply le_of_not_gt h_b
        ·
          apply NotInfiniteDiv.InfinitesimalSubAddDivS.NotInfinitesimal h_a h
        ·
          rw [Add.comm] at h
          apply NotInfiniteDiv.InfinitesimalSubAddDivS.NotInfinitesimal h_b h


-- created on 2025-12-09
-- updated on 2025-12-11
