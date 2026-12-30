module
import all Def.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferAmbientQuadrangle
import all Def.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferAmbientQuadrangle.Part2
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferCoverageExchange.Part2
public import Def.StatisticalMechanics.Code.FrontierA.GrahamCanonicalTransferAmbientQuadrangle.Part2
open Finset
open scoped symmDiff


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/GrahamCanonicalTransferAmbientQuadrangle.lean -/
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


theorem leftMaskFiberToSourceMaskFiber_injective
    (ends : I -> Sym2 W) (m : Finset I) (j k l zero : W)
    (p : Finset I × Finset I) :
    Function.Injective
      (leftMaskFiberToSourceMaskFiber ends m j k l zero p) := by
  intro c d h
  apply Subtype.ext
  apply Subtype.ext
  have hv := congrArg
    (fun x : leftSourceMaskFiber ends m j k l zero p => x.1) h
  simpa only [leftMaskFiberToSourceMaskFiber] using hv


theorem leftSourcePattern_of_sourceless_balancedSwap
    {ends : I -> Sym2 W} {m X Y : Finset I}
    {A B : Finset W} {c : ↑m -> Fin 4}
    (hleft : LeftSourcePattern ends m A B c)
    (hX : X ⊆ colorClass m c 1 ∪ colorClass m c 2)
    (hY : Y ⊆ colorClass m c 0 ∪ colorClass m c 3)
    (hsrcX : sources ends X = ∅)
    (hsrcY : sources ends Y = ∅) :
    LeftSourcePattern ends m A B (balancedSwap m X Y c) := by
  rcases hleft with ⟨h0, h1, h2, h3⟩
  have hY' : Y ⊆ colorClass m (middleSwapOn m X c) 0 ∪
      colorClass m (middleSwapOn m X c) 3 := by
    rwa [colorClass_middleSwapOn_zero, colorClass_middleSwapOn_three]
  unfold LeftSourcePattern balancedSwap
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [colorClass_outerSwapOn_zero m Y _ hY', sources_symmDiff,
      colorClass_middleSwapOn_zero, h0, hsrcY]
    simp
  · rw [colorClass_outerSwapOn_one, colorClass_middleSwapOn_one m X c hX,
      sources_symmDiff, h1, hsrcX]
    simp
  · rw [colorClass_outerSwapOn_two, colorClass_middleSwapOn_two m X c hX,
      sources_symmDiff, h2, hsrcX]
    simp
  · rw [colorClass_outerSwapOn_three m Y _ hY', sources_symmDiff,
      colorClass_middleSwapOn_three, h3, hsrcY]
    simp

theorem symmDiff_subset_of_subsets_ambient
    {A B S : Finset I} (hA : A ⊆ S) (hB : B ⊆ S) : A ∆ B ⊆ S := by
  intro i hi
  rcases Finset.mem_symmDiff.mp hi with hi | hi
  · exact hA hi.1
  · exact hB hi.1


end StatMech.GrahamGHS.FourColor
