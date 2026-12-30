module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.Claim21Lec10
public import Theorem.Bool.Atlas.v1.BooleanFunctions.code.Claim21Lec10
public import Theorem.Bool.Atlas.v1.BooleanFunctions.code.DisagreementStability
public import Def.v1.Atlas.BooleanFunctions.code.DisagreementStability
public section
open Finset BigOperators Real Filter
open scoped Real


namespace BooleanFourier

/--
[noiseStability_majority_tendsto](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Majority.lean)
-/
theorem noiseStability_majority_tendsto
  (ρ : ℝ) (h : ρ > -1) (h' : ρ < 1) :
  Filter.Tendsto (fun k => noiseStability ρ (majorityFn (2 * k + 1))) Filter.atTop
    (nhds (2 / π * Real.arcsin ρ)) := by
  sorry

end BooleanFourier

namespace BooleanFourier

/--
[noiseSensitivity_majority_tendsto](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Majority.lean)
-/
theorem noiseSensitivity_majority_tendsto
  {δ : ℝ}
-- given
  (h : δ > 0)
  (h' : δ ≤ 1 / 2) :
-- imply
  Filter.Tendsto (fun k => noiseSensitivityReal δ (majorityFn (2 * k + 1))) Filter.atTop (nhds (1 / π * Real.arccos (1 - 2 * δ))) := by
-- proof
  have hρ_gt : -1 < 1 - 2 * δ := by linarith [h']
  have hρ_lt : 1 - 2 * δ < 1 := by linarith [h]
  have hstab := noiseStability_majority_tendsto (1 - 2 * δ) hρ_gt hρ_lt
  have hcont : Filter.Tendsto
    (fun k => (1 - noiseStability (1 - 2 * δ) (majorityFn (2 * k + 1))) / 2)
    Filter.atTop
    (nhds ((1 - 2 / π * Real.arcsin (1 - 2 * δ)) / 2)) :=
    (Filter.Tendsto.const_sub 1 hstab).div_const 2
  have hfun_eq : (fun k => noiseSensitivityReal δ (majorityFn (2 * k + 1))) =
    (fun k => (1 - noiseStability (1 - 2 * δ) (majorityFn (2 * k + 1))) / 2) := by
    funext k
    exact noiseSensitivityReal_eq
  rw [hfun_eq]
  suffices heq : (1 - 2 / π * Real.arcsin (1 - 2 * δ)) / 2 =
    1 / π * Real.arccos (1 - 2 * δ) by
    rwa [← heq]
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have hpi_ne : π ≠ 0 := ne_of_gt Real.pi_pos
  field_simp

end BooleanFourier


-- created on 2026-10-23
-- updated on 2026-12-29
