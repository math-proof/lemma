/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/InfinityMaps.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.Buildings.code.Building.AffineMetric.Part3
@[expose] public section
open scoped Classical


namespace AffineBuilding

variable {V : Type}
/-- A geodesic ray parametrised by $\mathbb{R}_{\geq 0}$ rather than $\mathbb{N}$:
a map $\rho : \mathbb{R}_{\geq 0} \to V$ that is an isometry onto its image. -/
structure ContinuousGeodesicRay (b : Building V) (md : ApartmentMetricData b) where
  toFun : NNReal → V
  isometry : ∀ s t : NNReal,
    buildingDist b md (toFun s) (toFun t) = |(s : ℝ) - (t : ℝ)|

end AffineBuilding
