import Lemma.Hyperreal.Infinite.NotInfinitesimal.InfiniteDiv
import Lemma.Hyperreal.Infinite.NotInfinitesimal.InfinitesimalDiv
import Lemma.Hyperreal.LeStdPart.Le.NotInfinite
import Lemma.Hyperreal.NotInfiniteDiv.InfinitesimalDivSquare_AddAddSquareS_1.Infinite.Infinite
import Lemma.Nat.Gt0Add.Lt_0.Lt_0
import Lemma.Nat.Ne.of.Lt
import Lemma.Rat.DivSquareSub.eq.DivSubAddDivS.Ne_0.Ne_0
import Lemma.Rat.Gt0Div.of.Lt_0
open Hyperreal Int Nat Rat


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_a : a → ∞)
  (h_b : b → ∞)
  (h : ((a - b)² / (a² + b² + 1)) → 0)
  (h_0 : a > 0) :
-- imply
  b > 0 := by
-- proof
  have h_inf_ab := NotInfiniteDiv.InfinitesimalDivSquare_AddAddSquareS_1.Infinite.Infinite h_a h_b h
  rw [SquareSub.comm] at h
  rw [Add.comm (b := a²)] at h
  have h_inf_ba := NotInfiniteDiv.InfinitesimalDivSquare_AddAddSquareS_1.Infinite.Infinite h_b h_a h
  have h_a_ne_0 := Ne_0.Infinite h_a
  have h_b_ne_0 := Ne_0.Infinite h_b
  rw [DivSquareSub.eq.DivSubAddDivS.Ne_0.Ne_0 h_b_ne_0 h_a_ne_0] at h
  by_contra h_b_0
  simp at h_b_0
  have h_b_0 := Lt.of.Le.Ne  h_b_0 h_b_ne_0
  have h_div_ab_neg := Gt0Div.of.Gt_0.Lt_0 h_0 h_b_0
  have h_div_ba_neg := Gt0Div.of.Lt_0.Gt_0 h_b_0 h_0
  have h_mul_ba_neg := Gt0Mul.Gt_0.Lt_0 h_b_0 h_0
  have h_inf_add_divs := NotInfiniteAdd.NotInfinite.NotInfinite h_inf_ab h_inf_ba
  have h_eps_sub : ¬(a / b + b / a - 2) → 0 := by
    have h_le : a / b + b / a - 2 ≤ (-2 : ℝ) := by
      simp
      apply Le.of.Lt
      apply Gt0Add.Lt_0.Lt_0 h_div_ab_neg h_div_ba_neg
    have h_inf_sub_add_divs : ¬(a / b + b / a - 2) → ∞ := NotInfiniteSub.of.NotInfinite h_inf_add_divs (r := 2)
    have h_st_le := LeStdPart.Le.NotInfinite h_inf_sub_add_divs h_le
    apply NotInfinitesimal.NeStdPart_0
    linarith
  have h_inf_add : ¬(a / b + b / a + 1 / (b * a)) → ∞ := by
    apply NotInfiniteAdd.NotInfinite.NotInfinite h_inf_add_divs
    apply Infinitesimal.NotInfinite.InfiniteDiv
    ·
      apply NotInfinitesimal.Infinite
      apply InfiniteMul.Infinite.Infinite h_b h_a
    ·
      apply NotInfinite
  have h_neg : a / b + b / a + 1 / (b * a) < 0 := by
    apply Gt0Add.Lt_0.Lt_0
    ·
      apply Gt0Add.Lt_0.Lt_0 h_div_ab_neg h_div_ba_neg
    ·
      have := Gt0Div.of.Lt_0.left (d := 1) h_mul_ba_neg
      simp at this
      simpa
  have : NeZero (a / b + b / a + 1 / (b * a)) := ⟨Ne.of.Lt h_neg⟩
  have := Infinitesimal.NotInfinite.InfinitesimalDiv h_eps_sub h_inf_add
  contradiction


-- created on 2025-12-22
-- updated on 2026-12-31
