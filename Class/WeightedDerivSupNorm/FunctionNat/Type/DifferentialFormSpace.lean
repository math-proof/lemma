module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
public import Structure.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part2
public import Class.ManifoldDist.Type
public import Class.L2NormSpace.FunctionNat.Type.DifferentialFormSpace
@[expose] public section
open DifferentialFormSpace


/-- A scale-weighted $C^r$ sup-norm on sections: for each scale $k$ and order
$r$, a seminorm $\|s\|_{k,r}$ controlling derivatives up to order $r$ with
weights appropriate to the scale-$k$ geometry (used in Donaldson estimates). -/
class WeightedDerivSupNorm
    (Ω : ℕ → Type*) {VF : Type*} [inst : DifferentialFormSpace Ω VF] where
  weighted_supnorm : (k : ℕ) → (r : ℕ) → Ω 0 → ℝ
  weighted_supnorm_nonneg : ∀ (k r : ℕ) (s : Ω 0), 0 ≤ weighted_supnorm k r s
  weighted_supnorm_add : ∀ (k r : ℕ) (s t : Ω 0),
    weighted_supnorm k r (s + t) ≤ weighted_supnorm k r s + weighted_supnorm k r t
  weighted_supnorm_neg : ∀ (k r : ℕ) (s : Ω 0),
    weighted_supnorm k r (-s) ≤ weighted_supnorm k r s
