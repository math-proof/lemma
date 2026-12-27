module
import all Abbrev.StatisticalMechanics.Code.BeffaraDC.AnnulusDefs
import all Def.StatisticalMechanics.Code.BeffaraDC.AnnulusDefs.Part5
import all Def.StatisticalMechanics.Code.BeffaraDC.AnnulusDefs.Part8
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Foundations.ConfigSpace
public import Theorem.StatisticalMechanics.Code.Lattice.HypercubicLattice.Part5
public import Def.StatisticalMechanics.Code.Lattice.Clusters.Part7
public import Theorem.StatisticalMechanics.Code.TwoDim.Crossings.Part4
public import Def.StatisticalMechanics.Code.BeffaraDC.AnnulusDefs.Part8
open Set
open StatMech.Lattice
open SimpleGraph


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/BeffaraDC/AnnulusDefs.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace BeffaraDC

theorem IsSymmetricPair.symm {u₁ v₁ u₂ v₂ : Site 2}
    {γ₁ : LatticePath u₁ v₁} {γ₂ : LatticePath u₂ v₂}
    (h : IsSymmetricPair γ₁ γ₂) :
    diagReflFun '' {z | z ∈ γ₂.support} = {z | z ∈ γ₁.support} := by
  rw [← h, ← Set.image_comp, diagReflFun_involutive.comp_self, Set.image_id]


end BeffaraDC
end StatMech
