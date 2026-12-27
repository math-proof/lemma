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
@[expose] public section
open ChamberComplex
open scoped Classical


namespace AffineBuilding

variable {V : Type*}
/-- Data realising each apartment of a building as an isometric copy of a
Euclidean (inner product) space $E$: coordinates, the distance-as-norm
identity, and the fact that the geodesic point in the apartment maps to the
Euclidean barycentric combination. -/
structure EuclideanRealizationData {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Building V) (md : ApartmentMetricData b) where
  coord : { A : SimplicialComplex V // A ∈ b.apartmentSystem.apartments } → V → E
  dist_eq_norm : ∀ (A : { A // A ∈ b.apartmentSystem.apartments }) (u v : V),
    md.dist_fn A u v = ‖coord A u - coord A v‖
  coord_geodesic : ∀ (A : { A // A ∈ b.apartmentSystem.apartments })
    (x y z_t : V) (t : ℝ),
    (∃ s ∈ A.val.faces, x ∈ s) → (∃ s ∈ A.val.faces, y ∈ s) →
    (∃ s ∈ A.val.faces, z_t ∈ s) →
    md.dist_fn A z_t x = (1 - t) * md.dist_fn A x y →
    md.dist_fn A z_t y = t * md.dist_fn A x y →
    coord A z_t = t • coord A x + (1 - t) • coord A y

end AffineBuilding
