import Lemma.Int.EqSubAdd
import Lemma.Hyperreal.Infinitesimal.is.InfinitesimalNeg
import Lemma.Int.SubSub.eq.Neg
import Lemma.Hyperreal.Eq_0.InfinitesimalAdd.Infinitesimal
import Lemma.Hyperreal.Infinite.is.InfiniteSquare
import Lemma.Hyperreal.Infinite.is.InfiniteSub
import Lemma.Hyperreal.InfinitesimalDiv.NotInfinite.Infinite
import Lemma.Hyperreal.Ne_0.Infinite
import Lemma.Hyperreal.StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite
import Lemma.Hyperreal.StdPartPow.eq.PowStdPart.NotInfinite
import Lemma.Nat.AddAdd.eq.Add_Add
import Lemma.Rat.Div.eq.DivDivS.of.Ne_0
import Lemma.Rat.Div.eq.One.of.Ne_0
import Lemma.Rat.DivAdd.eq.AddDivS
import Lemma.Rat.DivSub.eq.SubDivS
import Lemma.Rat.SquareDiv.eq.DivSquareS
import Lemma.Hyperreal.NotInfinitesimal.NeStdPart_0
open Hyperreal Nat Rat Int ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_inf_a : a → ∞)
  (h_inf_b : ¬b → ∞) :
-- imply
  ¬((a - b)² / (a² + b² + 1)) → 0 := by
-- proof
  have h_a_ne_0 := Ne_0.Infinite h_inf_a
  have h_a₂_ne_0 := NeSquare_0.of.Ne_0 h_a_ne_0
  rw [Div.eq.DivDivS.of.Ne_0 h_a₂_ne_0]
  rw [DivSquareS.eq.SquareDiv]
  rw [AddAdd.eq.Add_Add]
  rw [DivAdd.eq.AddDivS]
  rw [DivSub.eq.SubDivS]
  repeat rw [Div.eq.One.of.Ne_0 (by assumption)]
  have h_inf_div_ba := InfinitesimalDiv.NotInfinite.Infinite h_inf_b h_inf_a
  have h_fin_sub_div : ¬(1 - b / a) → ∞ := by
    apply NotInfiniteSub.of.NotInfinite.left
    apply NotInfinite.Infinitesimal h_inf_div_ba
  have h_fin_square := NotInfiniteSquare.of.NotInfinite h_fin_sub_div
  have h_eps_add_div_square : ¬(1 + (b² + 1) / a²) → 0 := by
    apply NotInfinitesimalAdd.Ne_0.Infinitesimal.left
    apply InfinitesimalDiv.NotInfinite.Infinite
    ·
      apply NotInfiniteAdd.of.NotInfinite
      apply NotInfinitePow.of.NotInfinite h_inf_b
    ·
      apply InfinitePow.of.Infinite h_inf_a
    ·
      simp
  have h_st_square_sub : stdPart (1 - b / a)² = 1 := by
    rw [StdPartPow.eq.PowStdPart.NotInfinite h_fin_sub_div]
    suffices stdPart (1 - b / a) = 1 by
      simp [this]
    apply EqStdPart
    erw [SubSub.eq.Neg.comm]
    apply InfinitesimalNeg.of.Infinitesimal h_inf_div_ba
  have h_st_add_div_square : stdPart (1 + (b² + 1) / a²) = 1 := by
    apply EqStdPart
    erw [EqSubAdd.left]
    apply InfinitesimalDiv.NotInfinite.Infinite
    ·
      apply NotInfiniteAdd.of.NotInfinite
      apply NotInfinitePow.of.NotInfinite h_inf_b
    ·
      apply InfinitePow.of.Infinite h_inf_a
  have h_st_div := StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite h_fin_square h_eps_add_div_square
  simp [h_st_square_sub, h_st_add_div_square] at h_st_div
  apply NotInfinitesimal.NeStdPart_0 (by linarith)


-- created on 2025-12-21
-- updated on 2027-01-01
