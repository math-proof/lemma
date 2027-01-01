module
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairLoopFiber.Part3
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairCTypeHall
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairCTypeHall.Part4
public import Theorem.StatisticalMechanics.Code.FrontierD.FKMedialLoopVerticalWinding.Part3
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairLoopFiber.Part3
open Finset Matrix Polynomial


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexMarkedPairLoopFiber.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

noncomputable section

@[simp] theorem sixVertexMarkedDecoratedPairZeroEquivLoop_totalC
    (T : EvenTorus) (left right : Fin (T.width + 1))
    (decorated : SixVertexMarkedDecoratedPair T left right 0) :
    sixVertexLoopDecoratedPairTotalC
        (sixVertexMarkedDecoratedPairZeroEquivLoop T left right decorated) =
      sixVertexMarkedDecoratedPairTotalC decorated := by
  unfold sixVertexLoopDecoratedPairTotalC sixVertexMarkedDecoratedPairTotalC
  rfl


end
end StatMech.FrontierD
