module
import all Def.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part24
import all Def.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part25
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferAmbientQuadrangle.Part5
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalCollisionSquare
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalEdgeDegreeHall.Part6
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferMatching.Part16
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamGateDiscrepancy.Part15
public import Def.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part25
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


theorem canonicalStableRawPreferredSelfPreimage_spec
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (hloop : ∀ i ∈ m, ¬ (ends i).IsDiag)
    (hjk : j ≠ k) (hkl : k ≠ l) (hk0 : k ≠ zero)
    (p : Finset I × Finset I)
    (d : ↑(StatMech.FrontierA.finiteRelationNeighborhood
      (CanonicalRawGateRelated ends m j k l zero p)
      (canonicalRawCommonClosure ends m j k l zero p)))
    (hself : ∃ c : ↑(canonicalRawCommonClosure ends m j k l zero p),
      canonicalStableRawSelfBase ends m j k l zero
        hloop hjk hkl hk0 p c = d.1) :
    canonicalStableRawPreferredSelfPreimage ends m j k l zero
          hloop hjk hkl hk0 p d hself ∈
        canonicalStableRawSelfPreimageFinset ends m j k l zero
          hloop hjk hkl hk0 p d ∧
      ∀ c ∈ canonicalStableRawSelfPreimageFinset ends m j k l zero
          hloop hjk hkl hk0 p d,
        canonicalStableRawSourceRank ends m j k l zero p
            (canonicalStableRawPreferredSelfPreimage ends m j k l zero
              hloop hjk hkl hk0 p d hself) ≤
          canonicalStableRawSourceRank ends m j k l zero p c :=
  Classical.choose_spec
    ((canonicalStableRawSelfPreimageFinset ends m j k l zero
      hloop hjk hkl hk0 p d).exists_min_image
        (canonicalStableRawSourceRank ends m j k l zero p)
        (canonicalStableRawSelfPreimageFinset_nonempty
          ends m j k l zero hloop hjk hkl hk0 p d hself))


end StatMech.GrahamGHS.FourColor
