module
public import Theorem.Analysis.MeasureTheory.Section_1_3_3.Part2
public import Theorem.Analysis.MeasureTheory.Section_1_3_4.Part4
public import Instance.SeminormedAddCommGroup.PreL1


public section
noncomputable section


instance PreL1.inst_normedSpace {d:ℕ} : NormedSpace ℂ (PreL1 d) := {
  norm_smul_le := fun a F => by
    -- Goal: ‖a • F‖ ≤ ‖a‖ * ‖F‖
    -- ‖F‖ = F.integrable.norm for PreL1
    show (a • F).integrable.norm ≤ ‖a‖ * F.integrable.norm
    simp only [ComplexAbsolutelyIntegrable.norm, UnsignedAbsolutelyIntegrable.integ]
    -- Key fact: EReal.abs_fun (a • F.f) x = ‖a‖ * EReal.abs_fun F.f x
    have h_eq : ∀ x, EReal.abs_fun (a • F).f x = ‖a‖.toEReal * EReal.abs_fun F.f x := fun x => by
      simp only [EReal.abs_fun]
      -- Show ‖(a • F).f x‖ = ‖a‖ * ‖F.f x‖
      show (‖(a • F).f x‖ : EReal) = ‖a‖.toEReal * ‖F.f x‖.toEReal
      rw [show (a • F).f x = a * F.f x from rfl, norm_mul, EReal.coe_mul]
    have hf_abs := ComplexAbsolutelyIntegrable.abs F.f F.integrable
    have h_smul_eq : EReal.abs_fun (a • F).f = (fun x => ‖a‖.toEReal * EReal.abs_fun F.f x) := by
      funext x; exact h_eq x
    rw [h_smul_eq]
    have h_scale : UnsignedLebesgueIntegral (fun x => ‖a‖.toEReal * EReal.abs_fun F.f x) =
                   ‖a‖.toEReal * UnsignedLebesgueIntegral (EReal.abs_fun F.f) := by
      have h_eq' : (fun x => ‖a‖.toEReal * EReal.abs_fun F.f x) = (‖a‖.toEReal : EReal) • EReal.abs_fun F.f := by
        funext x; simp only [Pi.smul_apply, smul_eq_mul]
      rw [h_eq', UnsignedLebesgueIntegral]
      exact LowerUnsignedLebesgueIntegral.hom hf_abs.1 (norm_nonneg a)
    rw [h_scale]
    -- Now we have: (‖a‖.toEReal * UnsignedLebesgueIntegral (EReal.abs_fun F.f)).toReal ≤ ‖a‖ * (UnsignedLebesgueIntegral (EReal.abs_fun F.f)).toReal
    -- We actually have equality
    have h_finite : UnsignedLebesgueIntegral (EReal.abs_fun F.f) < ⊤ := hf_abs.2
    have h_nonneg : 0 ≤ UnsignedLebesgueIntegral (EReal.abs_fun F.f) := UnsignedLebesgueIntegral.nonneg hf_abs.1
    have h_ne_bot : UnsignedLebesgueIntegral (EReal.abs_fun F.f) ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h_nonneg)
    rw [EReal.toReal_mul]
    simp only [EReal.toReal_coe, le_refl]
}

