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
open Filter Topology


@[path]
private lemma main
  {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {d : ℕ}
  {spec : LinearTDSpec S d} [RobbinsMonro spec.α]
  {w : ℕ → (ℕ → S × S) → EuclideanVec d}
-- given
  (h : LinearTDIterates spec w) :
-- imply
  ∀ᵐ ω ∂spec.iid_samples, Tendsto (fun n => w n ω) atTop (𝓝 spec.td_fixed_point) :=
-- proof
  Real.All_Tendsto_AtTop.LyapunovFunction.Measurable.Measurable.All_Eq_Sum_SMulMulΜ_P.Eq.Any_AndLe0_All_Le_Mul_NormSub.MeasurableUncurry.IteratesOfResidual (MRP := spec.toFiniteMRP)
    ⟨h.init, fun n ω => by rw [h.step, LinearTDSpec.update_target, add_sub_cancel_right]⟩
    (Random.LinearTD.MeasurableUncurryUpdateTarget (spec := spec)) Random.LinearTD.Any_Ge_0AndAll_All_LeNormSubUpdateTarget_MulNormSub
    (by rw [LinearTDSpec.expected_update_target, Pi.add_apply, Random.LinearTD.ExpectedUpdateTdFixedPoint.eq.Zero, zero_add]; rfl) Random.LinearTD.ExpectedUpdateTarget.eq.Sum_Sum_SMul
    (Matrix.MeasurableHalfSq.of.Ge_1 (p := 2) (d := d) (by norm_num)) (Matrix.MeasurableHalfSq'.of.Ge_1 (p := 2) (d := d) (by norm_num)) Random.LinearTD.LyapunovFunctionHalfSq


-- created on 2026-09-26
-- updated on 2026-11-17
