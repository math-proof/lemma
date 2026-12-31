module
import all Def.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferMatching.Part3
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferComponentCut.Part4
public import Theorem.StatisticalMechanics.Code.Walls.gc7componenteven
public import Def.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferMatching.Part3
open Finset
open scoped symmDiff


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/GrahamCanonicalTransferMatching.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.GrahamGHS.FourColor

variable {I W : Type*} [Fintype I] [DecidableEq I]
  [Fintype W] [DecidableEq W]


@[simp] theorem mem_canonicalMaskRightNeighborhood_iff
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (p : Finset I × Finset I)
    (S : Finset (leftMaskFiber ends m j k l zero p))
    (q : rightMaskFiber ends m j k l zero p) :
    q ∈ canonicalMaskRightNeighborhood ends m j k l zero p S ↔
      ∃ c ∈ S, q ∈ canonicalMaskRightImages
        ends m j k l zero p c := by
  classical
  simp [canonicalMaskRightNeighborhood]


end StatMech.GrahamGHS.FourColor
