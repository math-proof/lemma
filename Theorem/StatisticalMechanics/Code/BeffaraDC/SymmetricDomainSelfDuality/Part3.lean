module
import all Def.StatisticalMechanics.Code.BeffaraDC.SymmetricDomainSelfDuality.Part7
public import Theorem.StatisticalMechanics.Code.BeffaraDC.AnnulusDefs.Part10
public import Theorem.StatisticalMechanics.Code.BeffaraDC.PlanarFKDuality.Part6
public import Theorem.StatisticalMechanics.Code.FK.MonoBC.Part4
public import Def.StatisticalMechanics.Code.BeffaraDC.SymmetricDomainSelfDuality.Part7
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

theorem mixedConnectionProbability_eq_openConnectionProbability
    (D : SymmetricDomain) (q : Real) :
    D.mixedConnectionProbability q = D.openConnectionProbability q := by
  unfold mixedConnectionProbability openConnectionProbability
  apply Finset.sum_congr rfl
  intro omega _
  simp only [mixedConnected_iff_openConnected]


end SymmetricDomain
end
end BeffaraDC
end StatMech
