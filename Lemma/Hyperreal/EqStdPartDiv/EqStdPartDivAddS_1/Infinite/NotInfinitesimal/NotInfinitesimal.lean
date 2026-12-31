import Lemma.Hyperreal.EqStdPartDiv.NotInfinitesimal.Infinitesimal
import Lemma.Hyperreal.Infinite.is.InfiniteAdd
import Lemma.Hyperreal.NotInfiniteDiv.NeStdPartAddDivS
import Lemma.Hyperreal.NotInfiniteInv.Infinite
import Lemma.Hyperreal.StdPartAdd.eq.AddStdPart.NotInfinite
import Lemma.Hyperreal.StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite
import Lemma.Hyperreal.StDiv.eq.InvStInv
import Lemma.Rat.Div_AddAddSquareS.eq.Div_Add_AddDivS.of.Ne_0.Ne_0
import Lemma.Rat.EqDiv.is.Eq_Div.of.Ne_0
import Lemma.Real.Eq_1.of.Add_Inv.eq.Two
import Lemma.Hyperreal.NotInfinitesimal.NeStdPart_0
import Lemma.Hyperreal.Ne_0.NotInfinitesimal
open Hyperreal Nat Rat Real ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : ¬a → 0)
  (h_b : ¬b → 0)
  (h_a_inf : a → ∞)
  (h : stdPart ((2 * a * b + 1) / (a² + b² + 1)) = 1) :
-- imply
  stdPart (a / b) = 1 := by
-- proof
  have h_a_ne_0 := Ne_0.NotInfinitesimal h_a
  have h_b_ne_0 := Ne_0.NotInfinitesimal h_b
  rw [Div_AddAddSquareS.eq.Div_Add_AddDivS.of.Ne_0.Ne_0 h_a_ne_0 h_b_ne_0] at h
  have h_ab := InfiniteMul.Infinite.NotInfinitesimal h_a_inf h_b
  have h_ab := InfinitesimalInv.of.Infinite h_ab
  have h_eq_add_st : stdPart ((a * b)⁻¹ + 2) = 2 := by
    rw [show (2 : ℝ*) = (2 : ℝ) by rfl]
    rw [StdPartAdd.eq.AddStdPart.NotInfinite]
    ·
      rw [EqSt_0.of.Infinitesimal h_ab]
      simp
    ·
      apply NotInfinite.Infinitesimal h_ab
  rw [StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite] at h
  ·
    rw [h_eq_add_st] at h
    have h := Eq_Div.of.EqDiv.Ne_0 (by simp) (y := 2) h
    conv_rhs at h => simp
    rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite] at h
    ·
      have h_eq_add_st : stdPart ((a * b)⁻¹ + (2 : ℝ)) = 2 := by
        assumption
      rw [StdPartAdd.eq.AddStdPart.NotInfinite] at h_eq_add_st
      ·
        rw [← h_eq_add_st] at h
        simp at h
        rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite] at h
        ·
          rw [StDiv.eq.InvStInv (a := b)] at h
          apply Eq_1.of.Add_Inv.eq.Two h
        ·
          apply NotInfiniteDiv.NeStdPartAddDivS
          linarith
        ·
          rw [Add.comm] at h
          apply NotInfiniteDiv.NeStdPartAddDivS
          linarith
      ·
        apply NotInfiniteInv.Infinite
        assumption
    ·
      apply NotInfiniteInv.Infinite
      assumption
    ·
      by_contra h_inf
      have h_inf := InfiniteAdd.Infinite.NotInfinite (NotInfinite.Infinitesimal h_ab) h_inf
      have := EqStdPart_0 h_inf
      linarith
  ·
    apply NotInfiniteAdd.of.NotInfinite
    apply NotInfinite.Infinitesimal h_ab
  ·
    by_contra h_eps
    have h_ne_eps := NotInfinitesimal.NeStdPart_0 (by linarith)
    linarith [EqStdPartDiv.NotInfinitesimal.Infinitesimal h_ne_eps h_eps]


-- created on 2025-12-20
-- updated on 2027-01-01
