import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Lemma.Matrix.MeasurableHalfSq.of.Ge_1
import Lemma.Matrix.MeasurableHalfSq'.of.Ge_1
import Lemma.Random.LinearTD.MeasurableUncurryUpdateTarget
import Lemma.Random.LinearTD.Any_Ge_0AndAll_All_LeNormSubUpdateTarget_MulNormSub
import Lemma.Random.LinearTD.ExpectedUpdateTarget.eq.Sum_Sum_SMul
import Lemma.Random.LinearTD.ExpectedUpdateTdFixedPoint.eq.Zero
import Lemma.Random.LinearTD.LyapunovFunctionHalfSq
import Lemma.Real.All_Tendsto_AtTop.LyapunovFunction.Measurable.Measurable.All_Eq_Sum_SMulMulΜ_P.Eq.Any_AndLe0_All_Le_Mul_NormSub.MeasurableUncurry.IteratesOfResidual
import Initialize.Tactic.Attr.Basic
open Filter Matrix Random Real Topology


@[path]
private lemma main
  [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {d : ℕ}
  {s : LinearTDSpec S d} [RobbinsMonro s.α]
  {w : ℕ → (ℕ → S × S) → EuclideanVec d}
-- given
  (h : LinearTDIterates s w) :
-- imply
  ∀ᵐ ω ∂s.iid_samples, Tendsto (fun n => w n ω) atTop (𝓝 s.td_fixed_point) :=
-- proof
  All_Tendsto_AtTop.LyapunovFunction.Measurable.Measurable.All_Eq_Sum_SMulMulΜ_P.Eq.Any_AndLe0_All_Le_Mul_NormSub.MeasurableUncurry.IteratesOfResidual (MRP := s.toFiniteMRP)
    ⟨h.init, fun n ω => by rw [h.step, LinearTDSpec.update_target, add_sub_cancel_right]⟩
    (LinearTD.MeasurableUncurryUpdateTarget (spec := s)) LinearTD.Any_Ge_0AndAll_All_LeNormSubUpdateTarget_MulNormSub
    (by rw [LinearTDSpec.expected_update_target, Pi.add_apply, LinearTD.ExpectedUpdateTdFixedPoint.eq.Zero, zero_add]; rfl) LinearTD.ExpectedUpdateTarget.eq.Sum_Sum_SMul
    (MeasurableHalfSq.of.Ge_1 (p := 2) (d := d) (by norm_num)) (MeasurableHalfSq'.of.Ge_1 (p := 2) (d := d) (by norm_num)) LinearTD.LyapunovFunctionHalfSq


-- created on 2026-09-26
-- updated on 2026-12-11
