import Lemma.Fin.Any_In_BraceCastAdd__NatAdd
import Lemma.Fin.CastAdd.ne.NatAdd
import Lemma.Fin.InjectiveNatAdd
import Lemma.Real.InvRotaryOn.eq.TRotaryOn.All_Eq_AddSumS_Get_Get.All_Any_In_BraceGetS.All_NeGetS.Injective.Injective
import Lemma.Real.Sum.eq.Add_Sum
import Def.FunctionFin_Real.Matrix_Fin_Real
open Fin Matrix Real
open scoped Matrix Real


/-- The half-split rotary matrix is invertible with inverse its transpose: \(R(\theta)^{-1} = R(\theta)^{\mathsf{T}}\). -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (φ : Fin d → ℝ) :
-- imply
  (φ.rotary)⁻¹ = (φ.rotary)ᵀ := by
-- proof
  simpa [Function.rotary] using
    InvRotaryOn.eq.TRotaryOn.All_Eq_AddSumS_Get_Get.All_Any_In_BraceGetS.All_NeGetS.Injective.Injective (Fin.castAdd_injective d d)
      (InjectiveNatAdd d) CastAdd.ne.NatAdd Any_In_BraceCastAdd__NatAdd
      (Sum.eq.Add_Sum (d := d)) φ


-- created on 2026-11-27
-- updated on 2026-12-11
