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
@[expose] public section
open ChamberComplex
open scoped Classical


namespace AffineBuilding

variable {V : Type*}
/-- A building $(\mathcal{B}, d)$ is CAT(0) if it is a complete geodesic metric
space satisfying the negative-curvature (CAT(0)) inequality on every geodesic
triangle. This is the geometric form of "non-positive curvature". -/
structure IsCAT0 (b : Building V) (md : ApartmentMetricData b) : Prop where
  metric : IsMetricSpace b md
  geodesic : IsGeodesic b md
  neg_curvature : NegCurvatureIneq b md

end AffineBuilding
