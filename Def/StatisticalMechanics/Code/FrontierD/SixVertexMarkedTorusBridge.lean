module
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexLocalMarkedDisagreementSwitch
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexSectorTransferBridge.Part2
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexMarkedTorusBridge
open Finset Matrix Polynomial


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexMarkedTorusBridge.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

noncomputable section

noncomputable def sixVertexTorusMarkedWeight
    {T : EvenTorus} (omega : SixVertexArrows T) : Real[X] :=
  ∏ v, sixVertexLocalMarkedPatternWeight
    (sixVertexLocalIncomingPattern omega v)


def sixVertexTorusCTypeCount
    {T : EvenTorus} (omega : SixVertexArrows T) : Nat :=
  ∑ v, if omega.IsCType v then 1 else 0

end
end StatMech.FrontierD
