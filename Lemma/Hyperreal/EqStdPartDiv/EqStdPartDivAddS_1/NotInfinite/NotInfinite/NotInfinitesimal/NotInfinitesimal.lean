import Lemma.Hyperreal.Infinite.is.InfiniteAdd
import Lemma.Hyperreal.Infinite.NotInfinitesimal.InfiniteDiv
import Lemma.Hyperreal.Infinite.NotInfinitesimal.InfinitesimalDiv
import Lemma.Hyperreal.NotInfiniteMul.of.NotInfinite.NotInfinite
import Lemma.Hyperreal.NotInfinitesimalAdd.NotInfinitesimal.NotInfinitesimal.GeMul
import Lemma.Hyperreal.StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite
import Lemma.Hyperreal.StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite
import Lemma.Hyperreal.StDiv.eq.InvStInv
import Lemma.Nat.Le0Add.of.Ge_0.Ge_0
import Lemma.Nat.Mul_Add.eq.AddMulS
import Lemma.Rat.Div_AddAddSquareS.eq.Div_Add_AddDivS.of.Ne_0.Ne_0
import Lemma.Rat.Div_Mul.eq.Div1.of.Ne_0
import Lemma.Rat.EqDiv.is.Eq_Div.of.Ne_0
import Lemma.Rat.EqDiv_1
import Lemma.Rat.GeInvSquare_0
import Lemma.Rat.MulDivS.eq.One.of.Ne_0.Ne_0
import Lemma.Real.Eq_1.of.Add_Inv.eq.Two
import Lemma.Hyperreal.Ne_0.NotInfinitesimal
open Hyperreal Nat Rat Real ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : ¬a → 0)
  (h_b : ¬b → 0)
  (h_a_inf : ¬a → ∞)
  (h_b_inf : ¬b → ∞)
  (h : stdPart ((2 * a * b + 1) / (a² + b² + 1)) = 1) :
-- imply
  stdPart (a / b) = 1 := by
-- proof
  have h_a_ne_0 := Ne_0.NotInfinitesimal h_a
  have h_b_ne_0 := Ne_0.NotInfinitesimal h_b
  rw [Div_AddAddSquareS.eq.Div_Add_AddDivS.of.Ne_0.Ne_0 h_a_ne_0 h_b_ne_0] at h
  have h_ab_inf := NotInfiniteMul.of.NotInfinite.NotInfinite h_a_inf h_b_inf
  have h_ab_eps := NotInfinitesimalMul.NotInfinitesimal.NotInfinitesimal h_a h_b
  have h_eq_st_add_inv : stdPart ((a * b)⁻¹ + 2) = stdPart (a * b)⁻¹ + 2 := by
    rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite]
    ·
      simp
    ·
      apply NotInfiniteInv.of.NotInfinitesimal h_ab_eps
    ·
      apply NotInfinite
  have h_inf_div_ab := Infinitesimal.NotInfinite.InfiniteDiv h_b h_a_inf
  have h_inf_div_ba := Infinitesimal.NotInfinite.InfiniteDiv h_a h_b_inf
  have h_eq_st_add_inv' : stdPart ((a * b)⁻¹ + (a / b + b / a)) = stdPart (a * b)⁻¹ + stdPart (a / b + b / a) := by
    rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite]
    ·
      apply NotInfiniteInv.of.NotInfinitesimal h_ab_eps
    ·
      apply NotInfiniteAdd.NotInfinite.NotInfinite h_inf_div_ab h_inf_div_ba
  rw [StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite] at h
  ·
    rw [h_eq_st_add_inv, h_eq_st_add_inv'] at h
    have h_add_st_ne_0 : stdPart (a * b)⁻¹ + 2 ≠ 0 := by
      by_contra h_add_st_ne_0
      rw [h_add_st_ne_0] at h
      simp at h
    have h := Eq_Div.of.EqDiv.Ne_0 h_add_st_ne_0 h
    rw [EqDiv_1] at h
    simp at h
    rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_inf_div_ab h_inf_div_ba] at h
    rw [StDiv.eq.InvStInv (a := b)] at h
    apply Eq_1.of.Add_Inv.eq.Two h
  ·
    apply NotInfiniteAdd.of.NotInfinite
    apply NotInfiniteInv.of.NotInfinitesimal h_ab_eps
  ·
    apply NotInfinitesimalAdd.NotInfinitesimal.NotInfinitesimal.GeMul
    ·
      rw [Inv.eq.Div1]
      rw [Mul_Add.eq.AddMulS]
      repeat rw [MulDivS.eq.DivMulS]
      simp
      conv_rhs =>
        arg 2
        rw [mul_comm (a := a) (b := b)]
      repeat rw [MulMul.eq.Mul_Mul]
      repeat rw [Div_Mul.eq.Div1.of.Ne_0 (by assumption)]
      simp [Mul.eq.Square]
      apply Le0Add.of.Ge_0.Ge_0
      repeat apply GeInvSquare_0
    ·
      have : NeZero (a * b) := ⟨Mul.ne.Zero.of.Ne_0.Ne_0 h_a_ne_0 h_b_ne_0⟩
      apply NotInfinitesimalInv.of.NotInfinite h_ab_inf
    ·
      apply NotInfinitesimalAdd.NotInfinitesimal.NotInfinitesimal.GeMul
      ·
        simp [MulDivS.eq.One.of.Ne_0.Ne_0 h_a_ne_0 h_b_ne_0]
      ·
        have : NeZero b := ⟨h_b_ne_0⟩
        apply Infinitesimal.NotInfinite.InfinitesimalDiv h_a h_b_inf
      ·
        have : NeZero a := ⟨h_a_ne_0⟩
        apply Infinitesimal.NotInfinite.InfinitesimalDiv h_b h_a_inf


-- created on 2025-12-20
-- updated on 2027-01-01
