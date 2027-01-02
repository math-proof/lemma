module
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part24
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamTightFamilyCutParity.Part5
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamStableRawTokenCutReroute.Part20
open Finset
open scoped symmDiff


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/GrahamStableRawTokenCutReroute.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.GrahamGHS.FourColor

variable {I W : Type*} [Fintype I] [DecidableEq I]
  [Fintype W] [DecidableEq W]


@[expose] noncomputable def canonicalStableRawReferenceSourceLeftToken
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (hloop : ∀ i ∈ m, ¬ (ends i).IsDiag)
    (hjk : j ≠ k) (hkl : k ≠ l) (hk0 : k ≠ zero)
    (p : Finset I × Finset I)
    (s : CanonicalStableRawExceptionalEdge
      ends m j k l zero hloop hjk hkl hk0 p)
    (hself : s.target.1 = canonicalStableRawSelfBase
      ends m j k l zero hloop hjk hkl hk0 p s.source) :
    CanonicalStableRawLeftSurplusToken
      ends m j k l zero hloop hjk hkl hk0 p := by
  classical
  let data := canonicalStableRawReferenceOwnerAlternateData
    ends m j k l zero hloop hjk hkl hk0 p s hself
  have htargetNe : data.target ≠ canonicalStableRawSelfBase
      ends m j k l zero hloop hjk hkl hk0 p s.source := by
    intro h
    apply data.target_ne_referenceSelf
    exact h.trans (canonicalStableRawReferenceOwner_sourceBase
      ends m j k l zero hloop hjk hkl hk0 p s hself)
  exact ⟨s.source, ⟨data.target, Finset.mem_erase.mpr
    ⟨htargetNe, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, data.sourceRelated⟩⟩⟩⟩

end StatMech.GrahamGHS.FourColor
