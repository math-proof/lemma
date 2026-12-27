module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
public import Structure.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part2
public import Class.ManifoldDist.Type
public import Class.L2NormSpace.FunctionNat.Type.DifferentialFormSpace
public import Class.WeightedDerivSupNorm.FunctionNat.Type.DifferentialFormSpace
@[expose] public section
open DifferentialFormSpace


/-- Pointwise evaluation of $0$-forms (i.e. functions/sections): a map
$(x, s) \mapsto |s(x)|$ taking nonnegative values and bounded by the
weighted $C^0$ sup-norm. -/
class PointwiseEval
    (Ω : ℕ → Type*) (VF : Type*) [inst : DifferentialFormSpace Ω VF] where
  peval : VF → Ω 0 → ℝ
  peval_nonneg : ∀ (x : VF) (s : Ω 0), 0 ≤ peval x s
  peval_le_supnorm : ∀ (wdn : WeightedDerivSupNorm Ω (inst := inst))
    (x : VF) (k : ℕ) (s : Ω 0), peval x s ≤ wdn.weighted_supnorm k 0 s
