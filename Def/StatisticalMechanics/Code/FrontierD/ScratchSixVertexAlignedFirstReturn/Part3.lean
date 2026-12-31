module
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part16
public import Theorem.StatisticalMechanics.Code.FrontierD.FKMedialCheckerboard
public import Theorem.StatisticalMechanics.Code.FrontierD.FKMedialBoundaryToggleParity.Part3
public import Theorem.StatisticalMechanics.Code.FrontierD.FiniteFirstReturn.Part8
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexPairSwitchNoUnitCounterexample.Part2
public import Theorem.StatisticalMechanics.Code.FrontierD.ScratchSixVertexAlignedFirstReturn
open StatMech.FrontierD


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/ScratchSixVertexAlignedFirstReturn.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace ScratchLocalRetieC

def strandSlot (pairing : Bool) (d : Fin 4) : Bool :=
  if pairing then ![false, true, false, true] d
  else ![false, true, true, false] d

def sideVertical (d : Fin 4) : Bool :=
  ![false, false, true, true] d

def horizontalSlot (p : SixVertexLocalIncomingPattern) (side : Bool) : Bool :=
  if side then p 1 else p 0

def localCIndicator (p : SixVertexLocalIncomingPattern) : Nat :=
  if p 0 = p 1 then 1 else 0

end ScratchLocalRetieC
