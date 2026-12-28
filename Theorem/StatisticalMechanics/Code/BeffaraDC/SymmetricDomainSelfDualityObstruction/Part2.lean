module
import all Def.StatisticalMechanics.Code.BeffaraDC.AnnulusDefs.Part5
import all Def.StatisticalMechanics.Code.BeffaraDC.SymmetricDomainSelfDualityObstruction.Part2
public import Theorem.StatisticalMechanics.Code.BeffaraDC.SymmetricDomainSelfDuality.Part12
public import Theorem.StatisticalMechanics.Code.FK.PcNontrivial.Part2
public import Def.StatisticalMechanics.Code.BeffaraDC.SymmetricDomainSelfDualityObstruction.Part2
open Set SimpleGraph
open StatMech.Lattice


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/BeffaraDC/SymmetricDomainSelfDualityObstruction.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace BeffaraDC

namespace SymmetricDomain

noncomputable section

@[simp] theorem diagReflFun_separatedSiteOne :
    diagReflFun separatedSiteOne = separatedSiteTwo := by
  rfl

@[simp] theorem diagReflFun_separatedSiteTwo :
    diagReflFun separatedSiteTwo = separatedSiteOne := by
  rfl


end
end SymmetricDomain
end BeffaraDC
end StatMech
