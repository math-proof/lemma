module
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferAmbientQuadrangle.Part5
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalCollisionSquare
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalEdgeDegreeHall.Part6
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferMatching.Part16
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamGateDiscrepancy.Part15
public import Def.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part6
import all Def.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part5
import all Def.StatisticalMechanics.Code.FrontierA.GrahamMaskFiberMiddleReversal.Part6
import all Def.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferAmbientQuadrangle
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


theorem exists_sourceMaskCycleAction_eq
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (p : Finset I × Finset I)
    (c d : leftSourceMaskFiber ends m j k l zero p) :
    ∃ z : sourceMaskCycleSpace ends p,
      sourceMaskCycleAction ends m j k l zero p c z = d := by
  let X := balancedMiddleDifference m c.1 d.1
  let Y := balancedOuterDifference m c.1 d.1
  have hprofile : fourColorMaskProfile m c.1 =
      fourColorMaskProfile m d.1 := c.2.2.trans d.2.2.symm
  have hmid : middleMask m c.1 = middleMask m d.1 :=
    congrArg Prod.fst hprofile
  have hout : outerMask m c.1 = outerMask m d.1 :=
    congrArg Prod.snd hprofile
  have hXsub : X ⊆ p.1 := by
    have h := balancedMiddleDifference_subset m c.1 d.1 hmid
    rw [show middleMask m c.1 = p.1 from congrArg Prod.fst c.2.2] at h
    exact h
  have hYsub : Y ⊆ p.2 := by
    have h := balancedOuterDifference_subset m c.1 d.1 hout
    rw [show outerMask m c.1 = p.2 from congrArg Prod.snd c.2.2] at h
    exact h
  have hXsrc : sources ends X = ∅ := by
    dsimp only [X]
    rw [balancedMiddleDifference, sources_symmDiff,
      c.2.1.2.1, d.2.1.2.1, symmDiff_self]
    simp
  have hYsrc : sources ends Y = ∅ := by
    dsimp only [Y]
    rw [balancedOuterDifference, sources_symmDiff,
      c.2.1.1, d.2.1.1, symmDiff_self]
    simp
  let z : sourceMaskCycleSpace ends p :=
    (⟨X, hXsub, hXsrc⟩, ⟨Y, hYsub, hYsrc⟩)
  refine ⟨z, ?_⟩
  apply Subtype.ext
  exact balancedSwap_difference m c.1 d.1 hmid hout


end StatMech.GrahamGHS.FourColor
