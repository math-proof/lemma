module
public import Theorem.v1.Atlas.Buildings.code.Building.Infinity
public import Def.v1.Atlas.Buildings.code.Building.InfinityConstruction.Part5
public import Structure.AffineBuilding.SphericalSimplicialComplex.BuildingAtInfinity_Md.IsSphericalBuilding_Md.IsSimplicialComplex
public import Theorem.Set.PointsAtInfinity.of.Vertices
public import Theorem.Finset.LabelMap.eq.ImageLabelMap.of.EqLabelMap_Head_ImageLabelMap_Head.IsChainAdjacent.Ne.All_EqLabelMap_ImageLabelMap
public import Def.v1.Atlas.Buildings.code.Building.Labels
public import Mathlib.Data.NNReal.Basic
public import Theorem.v1.Atlas.Buildings.code.Building.InfinityMaps.Part3
set_option linter.unusedSectionVars false
open AffineBuilding


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/InfinityMaps.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
variable {V : Type} [DecidableEq V]


namespace AffineBuilding

/-- Package a simplicial automorphism as a `BuildingIsometry`. -/
noncomputable def isometryOfAutomorphism
    {b : Building V} (md : ApartmentMetricData b)
    (f : V → V) (hf : IsSimplicialAutomorphism b f) :
    BuildingIsometry b md where
  toFun := f
  isometry := automorphism_is_isometry md f hf

end AffineBuilding
