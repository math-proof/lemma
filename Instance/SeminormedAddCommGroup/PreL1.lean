module
public import Theorem.Analysis.MeasureTheory.Section_1_3_3.Part2
public import Theorem.Analysis.MeasureTheory.Section_1_3_4.Part4


public section
noncomputable section


noncomputable instance PreL1.inst_seminormedAddCommGroup {d:ℕ} : SeminormedAddCommGroup (PreL1 d) := {
  norm F := F.integrable.norm
  neg F := ⟨ -F.f, F.integrable.of_neg ⟩
  zsmul := zsmulRec
  neg_add_cancel := fun F => by
    apply PreL1.ext
    funext x
    show (-F.f + F.f) x = (0 : EuclideanSpace' d → ℂ) x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_add_cancel]
  dist_self := fun F => by
    -- dist F F = ‖-F + F‖ where (-F + F).f = -F.f + F.f
    -- The goal after simp has { f := -F.f, ... } + F which is syntactically different from -F + F
    -- We use convert to bridge the gap
    suffices h : ComplexAbsolutelyIntegrable.zero.norm = 0 from by
      convert h using 2
      funext x
      show (-F.f + F.f) x = (0 : EuclideanSpace' d → ℂ) x
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_add_cancel]
    exact ComplexAbsolutelyIntegrable.norm_zero
  dist_comm := fun F G => by
    -- dist F G = ‖-F+G‖, dist G F = ‖-G+F‖
    simp only [ComplexAbsolutelyIntegrable.norm, UnsignedAbsolutelyIntegrable.integ]
    congr 1; congr 1; funext x; simp only [EReal.abs_fun]; congr 1
    show ‖(-F.f + G.f) x‖ = ‖(-G.f + F.f) x‖
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [show -F.f x + G.f x = -(F.f x - G.f x) from by ring,
        show -G.f x + F.f x = -(G.f x - F.f x) from by ring,
        norm_neg, norm_neg, norm_sub_rev]
  dist_triangle := fun F G H => by
    -- dist F H ≤ dist F G + dist G H
    -- All use ‖-X + Y‖ form. We need to avoid simp expanding things.
    -- The norm of a PreL1 P is P.integrable.norm = (UnsignedLebesgueIntegral (EReal.abs_fun P.f)).toReal
    -- dist X Y = ‖-X + Y‖ = (-X + Y).integrable.norm
    -- Let's set up abbreviations that will definitionally match the goal
    let FH : PreL1 d := -F + H
    let FG : PreL1 d := -F + G
    let GH : PreL1 d := -G + H
    -- The goal is: FH.integrable.norm ≤ FG.integrable.norm + GH.integrable.norm
    show FH.integrable.norm ≤ FG.integrable.norm + GH.integrable.norm
    simp only [ComplexAbsolutelyIntegrable.norm, UnsignedAbsolutelyIntegrable.integ]
    have h_eq : FH.f = FG.f + GH.f := by
      show (-F.f + H.f) = (-F.f + G.f) + (-G.f + H.f)
      funext x; simp only [Pi.add_apply, Pi.neg_apply]; ring
    have h_le : ∀ x, EReal.abs_fun FH.f x ≤ (EReal.abs_fun FG.f + EReal.abs_fun GH.f) x := fun x => by
      rw [h_eq]; simp only [EReal.abs_fun, Pi.add_apply]
      rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (norm_add_le (FG.f x) (GH.f x))
    have hfg_abs := FG.integrable.abs
    have hgh_abs := GH.integrable.abs
    have hfh_abs := FH.integrable.abs
    have h_mono : UnsignedLebesgueIntegral (EReal.abs_fun FH.f) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun FG.f + EReal.abs_fun GH.f) := by
      apply LowerUnsignedLebesgueIntegral.mono hfh_abs.1 (UnsignedMeasurable.add hfg_abs.1 hgh_abs.1)
      exact AlmostAlways.ofAlways h_le
    have h_add : UnsignedLebesgueIntegral (EReal.abs_fun FG.f + EReal.abs_fun GH.f) =
                 UnsignedLebesgueIntegral (EReal.abs_fun FG.f) + UnsignedLebesgueIntegral (EReal.abs_fun GH.f) := by
      apply LowerUnsignedLebesgueIntegral.add hfg_abs.1 hgh_abs.1 (UnsignedMeasurable.add hfg_abs.1 hgh_abs.1)
    have h_ineq : UnsignedLebesgueIntegral (EReal.abs_fun FH.f) ≤
                  UnsignedLebesgueIntegral (EReal.abs_fun FG.f) + UnsignedLebesgueIntegral (EReal.abs_fun GH.f) := by
      rw [← h_add]; exact h_mono
    have h_finite_fh : UnsignedLebesgueIntegral (EReal.abs_fun FH.f) < ⊤ := hfh_abs.2
    have h_finite_fg : UnsignedLebesgueIntegral (EReal.abs_fun FG.f) < ⊤ := hfg_abs.2
    have h_finite_gh : UnsignedLebesgueIntegral (EReal.abs_fun GH.f) < ⊤ := hgh_abs.2
    have h_nonneg_fh : UnsignedLebesgueIntegral (EReal.abs_fun FH.f) ≠ ⊥ := by
      exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hfh_abs.1))
    have h_nonneg_fg : UnsignedLebesgueIntegral (EReal.abs_fun FG.f) ≠ ⊥ := by
      exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hfg_abs.1))
    have h_nonneg_gh : UnsignedLebesgueIntegral (EReal.abs_fun GH.f) ≠ ⊥ := by
      exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (UnsignedLebesgueIntegral.nonneg hgh_abs.1))
    have h_sum_ne_top : UnsignedLebesgueIntegral (EReal.abs_fun FG.f) + UnsignedLebesgueIntegral (EReal.abs_fun GH.f) ≠ ⊤ :=
      (EReal.add_lt_top h_finite_fg.ne_top h_finite_gh.ne_top).ne_top
    rw [← EReal.toReal_add h_finite_fg.ne_top h_nonneg_fg h_finite_gh.ne_top h_nonneg_gh]
    exact EReal.toReal_le_toReal h_ineq h_nonneg_fh h_sum_ne_top
}

