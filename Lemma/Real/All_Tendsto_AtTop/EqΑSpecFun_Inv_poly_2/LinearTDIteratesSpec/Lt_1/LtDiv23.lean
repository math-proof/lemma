import Lemma.Matrix.MeasurableHalfSq.of.Ge_1
import Lemma.Matrix.MeasurableHalfSq'.of.Ge_1
import Lemma.Random.LinearTD.MeasurableUncurryUpdateTarget
import Lemma.Random.LinearTD.Any_Ge_0AndAll_All_LeNormSubUpdateTarget_MulNormSub
import Lemma.Random.LinearTD.ExpectedUpdateTarget.eq.Sum_Sum_SMul
import Lemma.Random.LinearTD.ExpectedUpdateTdFixedPoint.eq.Zero
import Lemma.Random.LinearTD.LyapunovFunctionHalfSq
import Lemma.Real.All_Tendsto_AtTop.LyapunovFunction.Measurable.Measurable.All_Eq_Sum_SMulMulΜ_P.Eq.Any_AndLe0_All_Le_Mul_NormSub.MeasurableUncurry.IteratesOfResidual.Lt_1.LtDiv23
open Filter Matrix Random Real Topology


@[path]
private lemma main
  [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {d : ℕ}
  {s : LinearTDSpec S d}
  {w : ℕ → (ℕ → S × S) → EuclideanVec d}
  {ν : ℝ}
-- given
  (h₀ : 2 / 3 < ν)
  (h₁ : ν < 1)
  (h₂ : LinearTDIterates s w)
  (h₃ : s.α = fun n : ℕ => inv_poly ν 2 n) :
-- imply
  ∀ᵐ ω ∂s.markov_samples, Tendsto (fun n => w n ω) atTop (𝓝 s.td_fixed_point) :=
-- proof
  All_Tendsto_AtTop.LyapunovFunction.Measurable.Measurable.All_Eq_Sum_SMulMulΜ_P.Eq.Any_AndLe0_All_Le_Mul_NormSub.MeasurableUncurry.IteratesOfResidual.Lt_1.LtDiv23 (MRP := s.toFiniteMRP) h₀ h₁
    ⟨h₂.init, fun n ω => by rw [h₂.step, h₃, LinearTDSpec.update_target, add_sub_cancel_right]⟩
    (LinearTD.MeasurableUncurryUpdateTarget (spec := s)) LinearTD.Any_Ge_0AndAll_All_LeNormSubUpdateTarget_MulNormSub
    (by rw [LinearTDSpec.expected_update_target, Pi.add_apply, LinearTD.ExpectedUpdateTdFixedPoint.eq.Zero, zero_add]; rfl) LinearTD.ExpectedUpdateTarget.eq.Sum_Sum_SMul
    (MeasurableHalfSq.of.Ge_1 (p := 2) (d := d) (by norm_num)) (MeasurableHalfSq'.of.Ge_1 (p := 2) (d := d) (by norm_num)) LinearTD.LyapunovFunctionHalfSq


-- created on 2026-09-26
-- updated on 2026-12-11
