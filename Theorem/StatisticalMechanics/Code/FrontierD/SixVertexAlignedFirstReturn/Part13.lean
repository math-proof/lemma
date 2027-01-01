module
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexAlignedFirstReturn.Part11
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexAlignedFirstReturn.Part15
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part16
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexPairSwitchNoUnitCounterexample.Part2
public import Theorem.StatisticalMechanics.Code.FrontierD.FKMedialCheckerboard
public import Theorem.StatisticalMechanics.Code.FrontierD.FKMedialBoundaryToggleParity.Part3
public import Theorem.StatisticalMechanics.Code.FrontierD.FiniteFirstReturn.Part8
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexAlignedFirstReturn.Part15
open StatMech.FrontierD


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexAlignedFirstReturn.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

@[simp] theorem doubledAlignedSlot_branchSwap
    {T : EvenTorus} {omega eta : SixVertexArrows T}
    (homega : omega.IceRule) (heta : eta.IceRule)
    (hdegree : SixVertexLocallyDegreeTwo omega eta)
    (layer : Bool) (x : DoubledAlignedState omega eta) :
    doubledAlignedSlot homega heta hdegree layer
        (doubledAlignedBranchSwap x) =
      !doubledAlignedSlot homega heta hdegree layer x := by
  rcases x with ⟨d, branch⟩
  cases branch <;>
    simp [doubledAlignedBranchSwap, doubledAlignedSlot]

end StatMech.FrontierD
