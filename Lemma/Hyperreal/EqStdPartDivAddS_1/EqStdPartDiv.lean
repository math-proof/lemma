import Lemma.Hyperreal.Le0StdPartInvMul.NotInfinitesimal.EqStdPartDiv
import Lemma.Hyperreal.Infinite.is.InfiniteAdd
import Lemma.Hyperreal.Ne_0.et.Ne_0.NotInfinitesimal.EqStdPartDiv
import Lemma.Hyperreal.NotInfiniteInvMul.NotInfinitesimal.EqStdPartDiv
import Lemma.Hyperreal.FunctionNot_Infty.FunctionNot_Infty
import Lemma.Hyperreal.StdPartAdd.eq.AddStdPart.NotInfinite
import Lemma.Hyperreal.StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite
import Lemma.Hyperreal.StdPartDiv.eq.Inv.EqStdPartDiv
import Lemma.Hyperreal.StdPartMul.eq.Mul_StdPart.NotInfinite
import Lemma.Hyperreal.StdPartPow.eq.PowStdPart.NotInfinite
import Lemma.Nat.Ne_0.of.Eq
import Lemma.Rat.Div.eq.One.of.Ne_0
import Lemma.Rat.Div_AddAddSquareS.eq.Div_Add_AddDivS.of.Ne_0.Ne_0
open Hyperreal Nat Rat ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h : stdPart (a / b) = 1) :
-- imply
  stdPart ((2 * a * b + 1) / (a² + b² + 1)) = 1 := by
-- proof
  if h_a : a → 0 then
    have h_b := Infinitesimal.Infinitesimal.StDiv.ne.Zero.left (by linarith) h_a (b := b)
    have h_a₀ := EqSt_0.of.Infinitesimal h_a
    have h_b₀ := EqSt_0.of.Infinitesimal h_b
    have h_a' := NotInfinite.Infinitesimal h_a
    have h_b' := NotInfinite.Infinitesimal h_b
    have h_a₂ := StdPartPow.eq.PowStdPart.NotInfinite h_a' (n := 2)
    have h_b₂ := StdPartPow.eq.PowStdPart.NotInfinite h_b' (n := 2)
    rw [h_a₀] at h_a₂
    rw [h_b₀] at h_b₂
    have h_ab := StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite h_a' h_b'
    rw [h_a₀, h_b₀] at h_ab
    have h_ab' := NotInfiniteMul.of.NotInfinite.NotInfinite h_a' h_b'
    have h_2ab := StdPartMul.eq.Mul_StdPart.NotInfinite 2 h_ab'
    have h_2ab' := FunctionNot_Infty.FunctionNot_Infty.left 2 h_ab'
    have h_add_2ab_1 := StdPartAdd.eq.AddStdPart.NotInfinite h_2ab' 1
    rw [h_2ab, Mul_Mul.eq.MulMul, h_ab] at h_add_2ab_1
    simp at h_add_2ab_1
    have h_a₂' := NotInfinitePow.of.NotInfinite h_a' (n := 2)
    have h_b₂' := NotInfinitePow.of.NotInfinite h_b' (n := 2)
    have h_ab' := StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_a₂' h_b₂'
    rw [h_a₂, h_b₂] at h_ab'
    have h_a₂b₂' := NotInfiniteAdd.NotInfinite.NotInfinite h_a₂' h_b₂'
    have h_add_a₂b₂_1 := StdPartAdd.eq.AddStdPart.NotInfinite h_a₂b₂' 1
    simp [h_ab'] at h_add_a₂b₂_1
    have h_st_add_2ab_1 := Ne_0.of.Eq h_add_2ab_1
    have h_st_add_2ab_1 := NotInfinite.NeStdPart_0 h_st_add_2ab_1
    have h_st_add_a₂b₂_1 := Ne_0.of.Eq h_add_a₂b₂_1
    have h_st_add_a₂b₂_1 := NotInfinitesimal.NeStdPart_0 h_st_add_a₂b₂_1
    have h_div := StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite h_st_add_2ab_1 h_st_add_a₂b₂_1
    simp [h_add_a₂b₂_1, h_add_2ab_1] at h_div
    assumption
  else
    have h_nonneg_st_inv_ab := Le0StdPartInvMul.NotInfinitesimal.EqStdPartDiv h h_a
    have h_ne_inf_inv_ab := NotInfiniteInvMul.NotInfinitesimal.EqStdPartDiv h h_a
    let ⟨h_a_ne_0, h_b_ne_0⟩ := Ne_0.et.Ne_0.NotInfinitesimal.EqStdPartDiv h h_a
    rw [Div_AddAddSquareS.eq.Div_Add_AddDivS.of.Ne_0.Ne_0 h_a_ne_0 h_b_ne_0]
    have h_2_ab_st := StdPartAdd.eq.AddStdPart.NotInfinite h_ne_inf_inv_ab 2
    have h_div_ba := StdPartDiv.eq.Inv.EqStdPartDiv h
    simp at h_div_ba
    have h_div_ab_ne_inf := NotInfinite.NeStdPart_0 (x := a / b) (by linarith)
    have h_div_ba_ne_inf := NotInfinite.NeStdPart_0 (x := b / a) (by linarith)
    have h_add_div_ab := StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_div_ab_ne_inf h_div_ba_ne_inf
    simp [h_div_ba, h] at h_add_div_ab
    norm_num at h_add_div_ab
    have h_add_div_ba_ne_inf := NotInfiniteAdd.NotInfinite.NotInfinite h_div_ab_ne_inf h_div_ba_ne_inf
    have h_add_inv_div_ab := StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_ne_inf_inv_ab h_add_div_ba_ne_inf
    rw [h_add_div_ab] at h_add_inv_div_ab
    have h_add_inv_ab_inf := NotInfiniteAdd.of.NotInfinite h_ne_inf_inv_ab (r := 2)
    have h_add_inv_div_ab_ne_inf := NotInfinitesimal.NeStdPart_0 (x := ((a * b)⁻¹ + (a / b + b / a))) (by linarith)
    have h_add_add_inv_div_ab_ne_inf := StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite h_add_inv_ab_inf h_add_inv_div_ab_ne_inf
    rw [h_add_inv_div_ab, h_2_ab_st] at h_add_add_inv_div_ab_ne_inf
    rwa [Div.eq.One.of.Ne_0] at h_add_add_inv_div_ab_ne_inf
    linarith


-- created on 2025-12-19
-- updated on 2027-01-01
