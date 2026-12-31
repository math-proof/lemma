import Lemma.Rat.Pow1.eq.One
import Lemma.Int.EqSub.is.Eq_Add
import Lemma.Rat.Div.ne.Zero.of.Ne_0.Ne_0
import Lemma.Hyperreal.GeStdPart.Ge.FunctionNot_Infty
import Lemma.Hyperreal.Lt0Mul.InfinitesimalDivAbs_AddAddAbsS_1.Infinite.Infinite
import Lemma.Hyperreal.Eq_0.Infinitesimal
import Lemma.Hyperreal.Infinitesimal.of.InfinitesimalAdd.Infinitesimal
import Lemma.Hyperreal.InfinitesimalSub.EqStdPart.Ne_0
import Lemma.Hyperreal.Lt0Mul.is.InfinitesimalDivSquareSub.Infinite.Infinite
import Lemma.Hyperreal.NotInfinitesimalDivAbs_AddAddAbsS_1.NotInfinite.Infinite
import Lemma.Hyperreal.NotInfinitesimalDivSquare_AddAddSquareS_1.NotInfinite.Infinite
import Lemma.Hyperreal.XEq.is.InfinitesimalDivSquareSub
import Lemma.Real.Eq_1.of.AddInv.eq.Two
open Hyperreal Int Nat Rat Real ArchimedeanClass


/--
attribute generated:
- [path](?lemma=Hyperreal.XEq.is.InfinitesimalDivAbsSub)
- [comm](?lemma=Hyperreal.InfinitesimalDivAbsSub.is.XEq)
- [mp](?lemma=Hyperreal.InfinitesimalDivAbsSub.of.XEq)
- [mpr](?lemma=Hyperreal.XEq.of.InfinitesimalDivAbsSub)

the operator `≈` (approximately equal) mimics the behavior of [torch.isclose](https://docs.pytorch.org/docs/stable/generated/torch.isclose.html) function, wherein:
- atol : absolute tolerance
  - is defined as `|a - b|`
  - is considered to be `0` in this context, as we are working with hyper-real numbers (with infinites and infinitesimals)
  - if the absolute tolerance `|a - b|` is infinitesimal, then `a` and `b` are guaranteed to be approximately equal, but not vice versa! (e.g., `a` and `b` are both infinite and differ by an infinite quantity, but their relative tolerance could still be infinitesimal)
- rtol : relative tolerance
  - is defined as `|a - b| / (|a| + |b| + 1)`
  - the addition of `1` in the denominator ensures stability when both `a` and `b` are close to zero
  - two hyper-real numbers `a` and `b` are considered approximately equal (close to each other) iff this relative tolerance is infinitesimal
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (a b : ℝ*) :
-- imply
  a ≈ b ↔ (|a - b| / (|a| + |b| + 1)) → 0 := by
-- proof
  rw [XEq.is.InfinitesimalDivSquareSub]
  have h_a_abs := GeAbs_0 a
  have h_b_abs := GeAbs_0 b
  have h_a_square := GeSquare_0 a
  have h_b_square := GeSquare_0 b
  constructor <;>
    intro h
  ·
    if h_inf_a : a → ∞ then
      have h_inf_a_abs := InfiniteAbs.of.Infinite h_inf_a
      if h_inf_b : b → ∞ then
        have h_a_ne_0 := Ne_0.Infinite h_inf_a
        have h_b_ne_0 := Ne_0.Infinite h_inf_b
        have h_inf_ab := NotInfiniteDiv.InfinitesimalDivSquare_AddAddSquareS_1.Infinite.Infinite h_inf_a h_inf_b h
        rw [SquareSub.comm] at h
        rw [Add.comm (b := a²)] at h
        have h_inf_ba := NotInfiniteDiv.InfinitesimalDivSquare_AddAddSquareS_1.Infinite.Infinite h_inf_b h_inf_a h
        have h_mul_pos := Lt0Mul.is.InfinitesimalDivSquareSub.Infinite.Infinite h_inf_b h_inf_a h
        rw [DivSquareSub.eq.DivSubAddDivS.Ne_0.Ne_0 h_b_ne_0 h_a_ne_0] at h
        have h_inf_add_divs := NotInfiniteAdd.NotInfinite.NotInfinite h_inf_ab h_inf_ba
        have h_st_sub_add_divs : stdPart (a / b + b / a - 2) = stdPart (a / b + b / a) - 2 := by
          rw [show (2 : ℝ*) = (2 : ℝ) by rfl]
          rw [StdPartSub.eq.SubStdPart.NotInfinite h_inf_add_divs]
        have h_st_add_add_divs : stdPart (a / b + b / a + 1 / (b * a)) = stdPart (a / b + b / a) := by
          rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_inf_add_divs]
          ·
            apply EqAdd.of.Eq_Sub.left
            conv_lhs => simp
            conv_rhs => simp
            apply EqSt_0.of.Infinitesimal
            apply InfinitesimalMul.Infinitesimal.Infinitesimal
            repeat apply InfinitesimalInv.of.Infinite (by assumption)
          ·
            conv =>
              arg 1
              arg 1
              arg 1
              simp
            apply NotInfiniteMul.of.NotInfinite.NotInfinite
            repeat apply NotInfiniteInv.Infinite (by assumption)
        have h := EqSt_0.of.Infinitesimal h
        have h_st_div : stdPart (b / a) > 0 := by
          apply GtStdPart_0.Gt_0.FunctionNot_Infty.NotInfinitesimal _ h_inf_ba
          ·
            apply Lt0Div.of.Lt0Mul h_mul_pos
          ·
            by_contra h_eps_ba
            have := InfinitesimalMul.NotInfinite.Infinitesimal h_eps_ba h_inf_ab
            rw [MulDivS.eq.One.of.Ne_0.Ne_0 (by assumption) (by assumption)] at this
            have := NotInfinitesimal.Ne_0 (r := 1) (by simp)
            contradiction
        have h_st_add_divs : stdPart (a / b + b / a) ≠ 0 := by
          rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_inf_ab h_inf_ba]
          rw [StDiv.eq.InvStInv (a := a)]
          linarith [GtInv_0.of.Gt_0 h_st_div]
        rw [StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite] at h
        ·
          rw [h_st_sub_add_divs, h_st_add_add_divs] at h
          rw [DivSub.eq.SubDivS] at h
          rw [Div.eq.One.of.Ne_0 h_st_add_divs] at h
          have h := Eq.of.Sub.eq.Zero h
          have h := EqMul.of.Eq_Div.Ne_0 h_st_add_divs h
          simp at h
          rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_inf_ab h_inf_ba] at h
          rw [StDiv.eq.InvStInv (a := a)] at h
          have h_st := Eq_1.of.AddInv.eq.Two h
          have h := InfinitesimalSub.EqStdPart.Ne_0 (by simp) h_st
          have h_a_ne_0 := NeAbs_0.of.Ne_0 h_a_ne_0
          rw [Div.eq.DivDivS.of.Ne_0 h_a_ne_0]
          rw [DivAbsS.eq.AbsDiv]
          rw [DivSub.eq.SubDivS]
          repeat rw [DivAdd.eq.AddDivS]
          repeat rw [Div.eq.One.of.Ne_0 (by assumption)]
          rw [DivAbsS.eq.AbsDiv]
          apply InfinitesimalDiv.NotInfinitesimal.Infinitesimal
          ·
            apply InfinitesimalAbs.of.Infinitesimal
            rwa [InfinitesimalSub.comm]
          ·
            apply NotInfinitesimal.NeStdPart_0
            suffices stdPart (1 + |b / a| + 1 / |a|) = 2 by
              linarith
            rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite]
            ·
              have h_st_inv : stdPart |a|⁻¹ = 0 := by
                rw [StInv.eq.InvSt]
                apply EqInv_0.of.Eq_0
                apply EqStdPart_0 h_inf_a_abs
              simp [h_st_inv]
              have h_inf_div := NotInfiniteAbs.of.NotInfinite h_inf_ba
              have := StdPartAdd.eq.Add_StdPart.NotInfinite h_inf_div (r := 1)
              simp at this
              rw [this]
              rw [StAbs.eq.AbsSt]
              norm_num [h_st]
            ·
              apply NotInfiniteAdd.of.NotInfinite.left
              apply NotInfiniteAbs.of.NotInfinite
              apply NotInfinite.NeStdPart_0
              linarith
            ·
              conv =>
                arg 1
                arg 1
                arg 1
                simp
              apply NotInfiniteInv.Infinite h_inf_a_abs
        ·
          apply NotInfiniteSub.of.NotInfinite
          apply NotInfiniteAdd.NotInfinite.NotInfinite h_inf_ab h_inf_ba
        ·
          rw [Add.comm]
          apply NotInfinitesimalAdd.of.NotInfinitesimal.Infinitesimal
          ·
            apply NotInfinitesimal.NeStdPart_0 h_st_add_divs
          ·
            apply InfinitesimalDiv.NotInfinite.Infinite
            ·
              apply NotInfinite
            ·
              apply InfiniteMul.Infinite.Infinite
              repeat assumption
      else
        have := NotInfinitesimalDivSquare_AddAddSquareS_1.NotInfinite.Infinite h_inf_a h_inf_b
        contradiction
    else if h_inf_b : b → ∞ then
      have h := NotInfinitesimalDivSquare_AddAddSquareS_1.NotInfinite.Infinite h_inf_b h_inf_a
      rw [SquareSub.comm] at h
      rw [Add.comm (b := b²)] at h
      contradiction
    else
      have : NeZero (a² + b² + 1) := ⟨by nlinarith⟩
      have h_inf_add_squares : ¬(a² + b² + 1) → ∞ := by
        apply NotInfiniteAdd.of.NotInfinite
        apply NotInfiniteAdd.NotInfinite.NotInfinite
        repeat apply NotInfinitePow.of.NotInfinite (by assumption)
      have h := NotInfinitesimalDiv.NotInfinitesimal.NotInfinite h_inf_add_squares h
      have h := Infinitesimal.of.InfinitesimalPow h
      apply InfinitesimalDiv.NotInfinitesimal.Infinitesimal
      ·
        apply InfinitesimalAbs.of.Infinitesimal h
      ·
        apply NotInfinitesimalAdd.Gt_0.Ge_0
        repeat linarith
  ·
    if h_inf_a : a → ∞ then
      have h_inf_a_abs := InfiniteAbs.of.Infinite h_inf_a
      if h_inf_b : b → ∞ then
        have h_a_ne_0 := Ne_0.Infinite h_inf_a
        have h_b_ne_0 := Ne_0.Infinite h_inf_b
        have h_inf_ab := NotInfiniteDiv.InfinitesimalDivAbs_AddAddAbsS_1.Infinite.Infinite h_inf_a h_inf_b h
        rw [AbsSub.comm] at h
        rw [Add.comm (b := |a|)] at h
        have h_inf_ba := NotInfiniteDiv.InfinitesimalDivAbs_AddAddAbsS_1.Infinite.Infinite h_inf_b h_inf_a h
        have h_mul_pos := Lt0Mul.InfinitesimalDivAbs_AddAddAbsS_1.Infinite.Infinite h_inf_b h_inf_a h
        rw [DivAbsSub.eq.DivAbsSubDiv.Ne_0.Ne_0 h_a_ne_0] at h
        have h_st_sub_add_divs : stdPart |b / a - 1| = |stdPart (b / a) - 1| := by
          rw [StAbs.eq.AbsSt]
          rw [show (1 : ℝ*) = (1 : ℝ) by simp]
          rw [StdPartSub.eq.SubStdPart.NotInfinite h_inf_ba]
        have h_st_add_add_divs : stdPart (|b / a| + |a|⁻¹ + 1) = |stdPart (b / a)| + 1 := by
          rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite]
          ·
            simp
            rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite]
            .
              rw [StAbs.eq.AbsSt]
              apply EqAdd.of.Eq_Sub.left
              conv_rhs => simp
              apply EqSt_0.of.Infinitesimal
              apply InfinitesimalInv.of.Infinite h_inf_a_abs
            .
              apply NotInfiniteAbs.of.NotInfinite h_inf_ba
            .
              apply NotInfiniteInv.Infinite h_inf_a_abs
          ·
            apply NotInfiniteAdd.NotInfinite.NotInfinite
            .
              apply NotInfiniteAbs.of.NotInfinite h_inf_ba
            .
              apply NotInfiniteInv.Infinite h_inf_a_abs
          .
            apply NotInfinite
        have h := EqSt_0.of.Infinitesimal h
        rw [StdPartDiv.eq.DivStdPartS.NotInfinitesimal.NotInfinite] at h
        ·
          rw [h_st_sub_add_divs, h_st_add_add_divs] at h
          have h_st_add_divs : |stdPart (b / a)| + 1 ≠ 0 := by
            apply Ne.of.Gt
            apply Lt0Add.of.Gt_0.Gt_0
            .
              apply GtAbs_0.Gt_0
              apply GtStdPart_0.Gt_0.FunctionNot_Infty.NotInfinitesimal _ h_inf_ba
              ·
                apply Lt0Div.of.Lt0Mul h_mul_pos
              ·
                by_contra h_eps_ba
                have := InfinitesimalMul.NotInfinite.Infinitesimal h_eps_ba h_inf_ab
                rw [MulDivS.eq.One.of.Ne_0.Ne_0 h_b_ne_0 h_a_ne_0] at this
                have := NotInfinitesimal.Ne_0 (r := 1) (by simp)
                contradiction
            .
              simp
          have h := Eq_0.of.Div.eq.Zero.Ne_0 h h_st_add_divs
          have h := Eq_0.of.EqAbs_0 h
          have h := Eq.of.Sub.eq.Zero h
          have h_a₂_ne_0 := NeSquare_0.of.Ne_0 h_a_ne_0
          rw [Div.eq.DivDivS.of.Ne_0 h_a₂_ne_0]
          rw [AddAdd.eq.Add_Add]
          repeat rw [DivAdd.eq.AddDivS]
          repeat rw [DivSquareS.eq.SquareDiv]
          rw [DivSub.eq.SubDivS]
          repeat rw [Div.eq.One.of.Ne_0 (by assumption)]
          rw [Pow1.eq.One]
          apply InfinitesimalDiv.NotInfinitesimal.Infinitesimal
          ·
            apply InfinitesimalSquare.Infinitesimal
            rw [InfinitesimalSub.comm]
            apply InfinitesimalSub.EqStdPart.NotInfinite h_inf_ba h
          ·
            rw [Add.comm]
            apply NotInfinitesimalAdd.Gt_0.Ge_0
            .
              apply Le0Add.of.Ge_0.Ge_0
              .
                apply GeSquare_0
              .
                simp
                apply GeSquare_0
            .
              simp
        ·
          apply NotInfiniteAbs.of.NotInfinite
          apply NotInfiniteSub.of.NotInfinite h_inf_ba
        ·
          apply NotInfinitesimalAdd.Gt_0.Ge_0
          ·
            apply Le0Add.of.Ge_0.Ge_0
            .
              apply GeAbs_0
            .
              simp
          ·
            simp
      else
        have := NotInfinitesimalDivAbs_AddAddAbsS_1.NotInfinite.Infinite h_inf_a h_inf_b
        contradiction
    else if h_inf_b : b → ∞ then
      have h := NotInfinitesimalDivAbs_AddAddAbsS_1.NotInfinite.Infinite h_inf_b h_inf_a
      rw [AbsSub.comm] at h
      rw [Add.comm (b := |b|)] at h
      contradiction
    else
      have : NeZero (|a| + |b| + 1) := ⟨by linarith⟩
      have h_inf_add_abss : ¬(|a| + |b| + 1) → ∞ := by
        apply NotInfiniteAdd.of.NotInfinite
        apply NotInfiniteAdd.NotInfinite.NotInfinite
        repeat apply NotInfiniteAbs.of.NotInfinite (by assumption)
      apply InfinitesimalDiv.NotInfinitesimal.Infinitesimal
      .
        apply InfinitesimalSquare.Infinitesimal
        apply Infinitesimal.of.InfinitesimalAbs
        apply NotInfinitesimalDiv.NotInfinitesimal.NotInfinite h_inf_add_abss h
      .
        have h_inf_add_squares : ¬(a² + b² + 1) → ∞ := by
          apply NotInfiniteAdd.of.NotInfinite
          apply NotInfiniteAdd.NotInfinite.NotInfinite
          repeat apply NotInfiniteSquare.of.NotInfinite (by assumption)
        have h_ge_add_add_square : (a² + b² + 1) ≥ 1 := by nlinarith
        have := GeStdPart.Ge.FunctionNot_Infty h_inf_add_squares h_ge_add_add_square
        apply NotInfinitesimal.NeStdPart_0
        linarith


-- created on 2025-12-09
-- updated on 2026-12-31
