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
public import Def.v1.Atlas.Buildings.code.Building.InfinityConstruction
public import Structure.AffineBuilding.InfinityLabelling.FunctionSimplexAtInfinity_MdFinset.All_Function_Imp_SubsetLabelMapS

@[expose] public section

set_option linter.unusedSectionVars false

open AffineBuilding

variable {V : Type} [DecidableEq V]


namespace AffineBuilding

/-- $X_\infty$ admits a labelling: there exists a label type $L_\infty$
with a corresponding `InfinityLabelling`. -/
def InfinityLabelling.IsPreservedBy
    {V : Type} [DecidableEq V]
    {b : Building V} {md : ApartmentMetricData b}
    {L_inf : Type*} [DecidableEq L_inf]
    (lab : InfinityLabelling (b := b) (md := md) L_inf)
    (F : SimplexAtInfinity b md → SimplexAtInfinity b md) : Prop :=
  ∀ σ : SimplexAtInfinity b md, lab.labelMap (F σ) = lab.labelMap σ

end AffineBuilding
