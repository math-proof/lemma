import Lemma.Hyperreal.Imp_Infty.is.Imp_Infty
import Lemma.Hyperreal.Infinitesimal.is.Infinitesimal
import Lemma.Hyperreal.InfinitesimalSub.of.StDiv.eq.One.NotInfinite
import Lemma.Hyperreal.XEq.is.OrInfinitesimalSSub
open Hyperreal Real


@[path, mt 1]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : ¬a → ∞)
  (h : a ≈ b) :
-- imply
  (a - b) → 0 := by
-- proof
  have h' := h.symm
  have h_b := NotImp_Infty.of.NotImp_Infty h' h_a
  obtain h_eps | h_eps := OrInfinitesimalSSub.of.XEq h
  ·
    assumption
  ·
    if h_a_eps : a → 0 then
      apply InfinitesimalSub.of.Infinitesimal.Infinitesimal h_a_eps
      apply Infinitesimal.of.Infinitesimal h h_a_eps
    else
      have h_b_eps := NotInfinitesimal.of.NotInfinitesimal h' h_a_eps
      rw [show (2 : ℝ*) = (2 : ℝ) by rfl] at h_eps
      have h_st := EqStdPart h_eps
      have h_div_ab := Infinitesimal.NotInfinite.InfiniteDiv h_b_eps h_a
      rw [StAdd.eq.AddStS.of.NotInfinite.NotInfinite h_div_ab] at h_st
      ·
        apply InfinitesimalSub.of.StDiv.eq.One.NotInfinite h_a
        apply Eq_1.of.Add_Inv.eq.Two
        rwa [InvStInv.eq.StDiv]
      ·
        apply Infinitesimal.NotInfinite.InfiniteDiv h_a_eps h_b


-- created on 2025-12-27
-- updated on 2026-12-31
