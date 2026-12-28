module
import all Def.StatisticalMechanics.Code.FrontierD.SixVertex
import all Def.StatisticalMechanics.Code.FrontierD.SixVertex.Part2
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBalancedTransferBridge.Part2
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBalancedTransferBridge.Part9
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexLocalDisagreementSwitch.Part4
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexPairSwitchNoUnitCounterexample
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexRectangleBoundary
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexDisagreementDecomposition.Part6
public import Instance.StatisticalMechanics.Code.FrontierD.SixVertexPairSwitchNoUnitCounterexample
open Finset


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexPairSwitchNoUnitCounterexample.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

theorem sixVertexFourByTwoLowArrows_ice :
    sixVertexFourByTwoLowArrows.IceRule := by
  decide +revert

theorem sixVertexFourByTwoHighArrows_ice :
    sixVertexFourByTwoHighArrows.IceRule := by
  decide +revert

theorem sixVertexFourByTwoLowArrows_seamCount :
    sixVertexUpCount (svTorusVerticalRows sixVertexFourByTwoTorus
      sixVertexFourByTwoLowArrows
      (svFinLast sixVertexFourByTwoTorus.height_pos)) = 0 := by
  decide +revert

theorem sixVertexFourByTwoHighArrows_seamCount :
    sixVertexUpCount (svTorusVerticalRows sixVertexFourByTwoTorus
      sixVertexFourByTwoHighArrows
      (svFinLast sixVertexFourByTwoTorus.height_pos)) = 2 := by
  decide +revert


theorem sixVertexFourByTwo_localDisagreementDegree_two
    (v : sixVertexFourByTwoTorus.Vertex) :
    (∑ d, if sixVertexLocalIncomingPattern sixVertexFourByTwoLowArrows v d ≠
        sixVertexLocalIncomingPattern sixVertexFourByTwoHighArrows v d
      then 1 else 0) = 2 := by
  decide +revert


end StatMech.FrontierD
