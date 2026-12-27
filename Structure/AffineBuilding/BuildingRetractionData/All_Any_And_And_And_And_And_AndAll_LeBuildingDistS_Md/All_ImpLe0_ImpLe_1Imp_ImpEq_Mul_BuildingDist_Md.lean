/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/AffineCurvature.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.Buildings.code.Building.AffineMetric.Part5
public import Theorem.Set.IsBoundedImage.of.IsBounded.IsSimilitude
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Def.v1.Atlas.Buildings.code.Building.AffineCurvature
public import Structure.AffineBuilding.IsCAT0.IsMetricSpace_Md.IsGeodesic_Md.NegCurvatureIneq_Md
public import Structure.AffineBuilding.EuclideanRealizationData.FunctionBrace_Function.All_Eq_NormSubCoordS.All_Imp_Imp_Imp_ImpEq_MulSub1_DistFnMd
@[expose] public section
open ChamberComplex
open scoped Classical


namespace AffineBuilding

variable {V : Type*}
/-- Data witnessing that a building admits suitable retractions: for any four
vertices $x, y, z, z_t$ there is a distance-non-increasing retraction $\rho$
to an apartment $A$ containing $x$, $y$, $\rho z$ and fixing $x$ and $y$,
together with the assertion that a geodesic point $z_t$ remains in any
apartment containing both endpoints. -/
structure BuildingRetractionData (b : Building V) (md : ApartmentMetricData b) where
  retract_exists : ∀ (x y z z_t : V),
    ∃ (ρ : V → V) (A : { A // A ∈ b.apartmentSystem.apartments }),
      (∃ s ∈ A.val.faces, x ∈ s) ∧ (∃ s ∈ A.val.faces, y ∈ s) ∧
      (∃ s ∈ A.val.faces, ρ z ∈ s) ∧
      ρ x = x ∧ ρ y = y ∧
      (∀ u v, buildingDist b md (ρ u) (ρ v) ≤ buildingDist b md u v) ∧
      buildingDist b md z z_t = buildingDist b md (ρ z) z_t
  zt_in_apt : ∀ (x y z_t : V) (t : ℝ),
    0 ≤ t → t ≤ 1 →
    buildingDist b md z_t x = (1 - t) * buildingDist b md x y →
    buildingDist b md z_t y = t * buildingDist b md x y →
    ∀ (A : { A // A ∈ b.apartmentSystem.apartments }),
      (∃ s ∈ A.val.faces, x ∈ s) → (∃ s ∈ A.val.faces, y ∈ s) →
      (∃ s ∈ A.val.faces, z_t ∈ s)

end AffineBuilding
