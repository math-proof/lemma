/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/IsoradialDualPrefactor.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialKacWardRibbonIdentification.Part7
public import Theorem.StatisticalMechanics.Code.FrontierA.SimpleGraphCellularRibbonEmbedding.Part3
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialDualPrefactor.Part5
public import Structure.StatMech.FrontierA.IsoradialDualConePhaseBalance.EqDualVertexCount_CardDualVertex.EqMulS
@[expose] public section


namespace StatMech.FrontierA

open Finset
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]
structure IsoradialDualGaussBonnetParity
    (PrimalVertex DualVertex : Type*)
    [Fintype PrimalVertex] [Fintype DualVertex]
    {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (R : RibbonPermutationSystem E Dart) (C : CellularRibbonDualData R)
    (primalExceptional : PrimalVertex -> Bool)
    (dualExceptional : DualVertex -> Bool) where
  primalVertexCount_eq : C.primalVertexCount = Fintype.card PrimalVertex
  dualVertexCount_eq : C.dualVertexCount = Fintype.card DualVertex
  exceptionParity :
    (coneExceptionCount primalExceptional +
      coneExceptionCount dualExceptional + 1) % 2 = C.genus % 2

end StatMech.FrontierA
