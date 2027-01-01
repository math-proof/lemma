module
import all Def.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part21
import all Def.StatisticalMechanics.Code.FrontierA.GrahamGateDiscrepancy.Part12
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferAmbientQuadrangle.Part5
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalCollisionSquare
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalEdgeDegreeHall.Part6
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferMatching.Part16
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamGateDiscrepancy.Part15
public import Def.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part21
open Finset
open scoped symmDiff


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/GrahamMaskFiberMiddleReversal.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.GrahamGHS.FourColor

open StatMech.Sharpness.RandomCurrent

variable {I W : Type*} [Fintype I] [DecidableEq I]
  [Fintype W] [DecidableEq W]


theorem canonicalStableRawCollisionSurplus_iff_expands
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (p : Finset I × Finset I) :
    CanonicalStableRawCollisionSurplus ends m j k l zero p ↔
      (canonicalRawCommonClosure ends m j k l zero p).card ≤
        (StatMech.FrontierA.finiteRelationNeighborhood
          (CanonicalRawGateRelated ends m j k l zero p)
          (canonicalRawCommonClosure ends m j k l zero p)).card := by
  classical
  let T := canonicalRawCommonClosure ends m j k l zero p
  let R := CanonicalRawGateRelated ends m j k l zero p
  let U := StatMech.FrontierA.finiteRelationNeighborhood R T
  have hiff :=
    StatMech.FrontierA.bipartiteNeighborhood_collisionSurplus_iff_card_le
      R T U (by
        simp only [U, StatMech.FrontierA.finiteRelationNeighborhood])
  simpa only [CanonicalStableRawCollisionSurplus, T, R, U] using hiff


end StatMech.GrahamGHS.FourColor
