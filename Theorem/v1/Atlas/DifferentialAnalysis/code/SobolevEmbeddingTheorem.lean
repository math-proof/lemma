/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SobolevEmbeddingTheorem.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.DifferentialAnalysis.code.SobolevEmbedding.Part5
public import Theorem.Real.Atlas.v1.DifferentialAnalysis.code.SobolevEmbedding

@[expose] public section

open scoped ZeroAtInfty
open MeasureTheory Filter Topology


noncomputable section

namespace SobolevEmbedding

/-- Sobolev embedding (continuity, alternate form): for `n < 2m`, every Sobolev space element
in `SobolevSpace n m` admits a continuous representative. -/
theorem sobolevSpace_toFun_continuous' {n m : ℕ} (hm : n < 2 * m)
    (u : SobolevSpace n m) : Continuous u.toFun := by
-- upstream gap: legacy proof adaptation deferred (sobolevEmbedding_strong missing upstream)
  sorry

theorem sobolevSpace_toFun_zeroAtInfty' {n m : ℕ} (hm : n < 2 * m)
    (u : SobolevSpace n m) :
    Tendsto u.toFun (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
-- upstream gap: legacy proof adaptation deferred (sobolevEmbedding_strong missing upstream)
  sorry

theorem sobolevSpace_contDiff' {n m k : ℕ} (hkm : k ≤ m) (hm : n < 2 * (m - k))
    (u : SobolevSpace n m) : ContDiff ℝ (k : ℕ∞) u.toFun := by
-- upstream gap: legacy proof adaptation deferred (sobolevEmbedding_strong missing upstream)
  sorry

theorem sobolevSpace_iteratedFDeriv_norm_tendsto_zero' {n m : ℕ}
    (u : SobolevSpace n m) (j : ℕ) (hj : j ≤ m) (hm : n < 2 * (m - j)) :
    Tendsto
      (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖iteratedFDeriv ℝ j u.toFun x‖)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
-- upstream gap: legacy proof adaptation deferred (sobolevEmbedding_strong missing upstream)
  sorry

