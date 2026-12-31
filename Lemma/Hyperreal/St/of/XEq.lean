import Lemma.Rat.Eq_Div.is.EqMul.of.Ne_0
import Lemma.Hyperreal.EqSt_0.is.Infinite.ou.Infinitesimal
import Lemma.Hyperreal.Imp_Infty.is.Imp_Infty
import Lemma.Hyperreal.Infinitesimal.is.Infinitesimal
import Lemma.Hyperreal.StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite
open Hyperreal Rat ArchimedeanClass


/--
attribute generated:
- [path](?lemma=Hyperreal.St.of.XEq)
- [mt](?lemma=Hyperreal.St.of.XEq)
-/
@[path, mt]
private lemma main
  {a b : ℝ*}
-- given
  (h : a ≈ b) :
-- imply
  stdPart a = stdPart b := by
-- proof
  if h_a : a → 0 then
    have h_b := Infinitesimal.of.Infinitesimal h h_a
    have h_a := EqSt_0.of.Infinitesimal h_a
    have h_b := EqSt_0.of.Infinitesimal h_b
    grind
  else if h_a_inf : a → ∞ then
    have h_b := Imp_Infty.of.Imp_Infty h h_a_inf
    have h_a := EqStdPart_0 h_a_inf
    have h_b := EqStdPart_0 h_b
    grind
  else
    have h' := h.symm
    have h_b := NotInfinitesimal.of.NotInfinitesimal h' h_a
    have h := OrAndS.of.XEq h
    simp [h_a, h_b] at h
    have h_st := EqStdPart h
    rw [StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite h_a_inf h_b] at h_st
    have h_b_inf := NotImp_Infty.of.NotImp_Infty h' h_a_inf
    have h_st_b := NeSt_0.of.NotInfinite.NotInfinitesimal ⟨h_b_inf, h_b⟩
    have h_st := Eq_Mul.of.EqDiv.Ne_0 h_st_b h_st
    aesop


-- created on 2025-12-27
-- updated on 2027-01-01
