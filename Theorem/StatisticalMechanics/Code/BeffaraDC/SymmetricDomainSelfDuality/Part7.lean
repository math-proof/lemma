module
import all Def.StatisticalMechanics.Code.BeffaraDC.SymmetricDomainSelfDuality.Part10
import all Def.StatisticalMechanics.Code.BeffaraDC.SymmetricDomainSelfDuality.Part11
import all Def.StatisticalMechanics.Code.BeffaraDC.SymmetricDomainSelfDuality.Part2
public import Theorem.StatisticalMechanics.Code.BeffaraDC.AnnulusDefs.Part10
public import Theorem.StatisticalMechanics.Code.BeffaraDC.PlanarFKDuality.Part6
public import Theorem.StatisticalMechanics.Code.FK.MonoBC.Part4
public import Def.StatisticalMechanics.Code.BeffaraDC.SymmetricDomainSelfDuality.Part11
open Finset SimpleGraph
open scoped BigOperators
open StatMech.Lattice


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/BeffaraDC/SymmetricDomainSelfDuality.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace BeffaraDC

noncomputable section

namespace SymmetricDomain

theorem overlappingSingletonDomain_boundaryBlocksOverlap :
    overlappingSingletonDomain.BoundaryBlocksOverlap := by
  refine ⟨⟨![0, 0], by simp [overlappingSingletonDomain]⟩, ?_, ?_⟩ <;>
    simp [OnGammaOne, OnGammaTwo, overlappingSingletonDomain]


theorem overlappingSingletonDomain_no_mixedDualComplementRN (q : Real) :
    MixedDualComplementRN overlappingSingletonDomain q → False :=
  no_mixedDualComplementRN_of_boundaryBlocksOverlap _ q
    overlappingSingletonDomain_boundaryBlocksOverlap


end SymmetricDomain
end
end BeffaraDC
end StatMech
