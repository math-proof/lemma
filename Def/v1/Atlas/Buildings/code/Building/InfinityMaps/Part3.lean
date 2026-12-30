/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/InfinityMaps.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Theorem.v1.Atlas.Buildings.code.Building.Infinity
public import Def.v1.Atlas.Buildings.code.Building.InfinityConstruction.Part5
public import Structure.AffineBuilding.SphericalSimplicialComplex.BuildingAtInfinity_Md.IsSphericalBuilding_Md.IsSimplicialComplex
public import Def.v1.Atlas.Buildings.code.Building.Labels
public import Mathlib.Data.NNReal.Basic
public import Structure.v1.Atlas.Buildings.code.Building.InfinityMaps
public import Def.v1.Atlas.Buildings.code.Building.AffineMetric.Part3
public import Mathlib.Basic.NNReal.Basic
public import Structure.AffineBuilding.ContinuousGeodesicRay.FunctionNNReal.All_EqBuildingDist_Md_ToFun_AbsSub

@[expose] public section

set_option linter.unusedSectionVars false

open AffineBuilding

open scoped Classical

variable {V : Type}


namespace AffineBuilding

/-- Two continuous geodesic rays are parallel iff they stay within a uniform
distance $C \geq 0$ of each other at all times $t \geq 0$. -/
def ContinuousGeodesicRay.Parallel (b : Building V) (md : ApartmentMetricData b)
    (ρ₁ ρ₂ : ContinuousGeodesicRay b md) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : NNReal,
    buildingDist b md (ρ₁.toFun t) (ρ₂.toFun t) ≤ C

/-- Points at infinity in the continuous parametrisation: parallelism classes
of continuous geodesic rays. -/
def ContinuousPointAtInfinity (b : Building V) (md : ApartmentMetricData b) :=
  Quot (ContinuousGeodesicRay.Parallel b md)

/-- Pushforward of a continuous geodesic ray under a building isometry. -/
noncomputable def BuildingIsometry.pushforwardContinuousRay
    {b : Building V} {md : ApartmentMetricData b}
    (φ : BuildingIsometry b md) (ρ : ContinuousGeodesicRay b md) :
    ContinuousGeodesicRay b md where
  toFun := φ.toFun ∘ ρ.toFun
  isometry := fun s t => by
    simp only [Function.comp]
    rw [φ.isometry]
    exact ρ.isometry s t

end AffineBuilding
