module
import all Def.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part16
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferAmbientQuadrangle.Part5
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalCollisionSquare
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalEdgeDegreeHall.Part6
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferMatching.Part16
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamGateDiscrepancy.Part15
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part16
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


noncomputable def canonicalDiscrepancyReferenceSelector
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (p : Finset I × Finset I)
    (hsingle : CanonicalDiscrepancySingletonExpansion
      ends m j k l zero p)
    (c : negativeReversalGateFiber ends m j k l zero p) :
    leftMaskFiber ends m j k l zero p :=
  Classical.choose ((mem_canonicalMaskRightImages_iff
    ends m j k l zero p
      (negativeReversalGateToLeftMaskFiber ends m j k l zero p c)
      (positiveReversalGateToRightMaskFiber ends m j k l zero p
        (canonicalDiscrepancyTargetSelector
          ends m j k l zero p hsingle c))).mp
    (canonicalDiscrepancyTargetSelector_related
      ends m j k l zero p hsingle c))

end StatMech.GrahamGHS.FourColor
