module
import all Def.StatisticalMechanics.Code.FrontierA.GrahamFourColorBalancedCore.Part3
import all Def.StatisticalMechanics.Code.FrontierA.GrahamFourColorBalancedCore.Part7
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Ising.GKS.Part5
public import Theorem.StatisticalMechanics.Code.Ising.GKS2.Part4
public import Theorem.StatisticalMechanics.Code.Ising.AizenmanBarsky.Part5
public import Theorem.StatisticalMechanics.Code.Ising.GHSThreePoint
public import Theorem.StatisticalMechanics.Code.Ising.CorrelationRatio
public import Theorem.StatisticalMechanics.Code.Ising.CurrentWeight.Part2
public import Theorem.StatisticalMechanics.Code.Sharpness.GhostCurrentRep
public import Theorem.StatisticalMechanics.Code.Sharpness.ClaimIsingFull.Part4
public import Theorem.StatisticalMechanics.Code.Sharpness.BackbonePropsFull.Part4
public import Theorem.StatisticalMechanics.Code.Sharpness.Simon.Part3
public import Theorem.StatisticalMechanics.Code.Walls.gc10ghostfourpoint
public import Theorem.StatisticalMechanics.Code.Walls.ghc_urselleqgap
public import Theorem.StatisticalMechanics.Code.Walls.vbgtriangle.Part3
public import Theorem.StatisticalMechanics.Code.Walls.gc7ghosteven
public import Def.StatisticalMechanics.Code.FrontierA.GrahamFourColorBalancedCore.Part7
open scoped BigOperators symmDiff
open Finset


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/GrahamFourColorBalancedCore.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace GrahamGHS

open Ising

open Sharpness


namespace FourColor

variable {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι]


theorem middleSwapOn_involutive (m X : Finset ι) (c : ↑m → Fin 4) :
    middleSwapOn m X (middleSwapOn m X c) = c := by
  funext i
  by_cases hi : (i : ι) ∈ X <;> simp [middleSwapOn, hi]

private theorem mem_colorClass_at {m : Finset ι} {i : ι} (hi : i ∈ m)
    (c : ↑m → Fin 4) (a : Fin 4) : i ∈ colorClass m c a ↔ c ⟨i, hi⟩ = a := by
  rw [colorClass, Finset.mem_map]
  constructor
  · rintro ⟨⟨j, hj⟩, h, rfl⟩
    exact (Finset.mem_filter.mp h).2
  · exact fun h => ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, rfl⟩

theorem colorClass_middleSwapOn_zero (m X : Finset ι) (c : ↑m → Fin 4) :
    colorClass m (middleSwapOn m X c) 0 = colorClass m c 0 := by
  have hswap : ∀ x : Fin 4, Equiv.swap (1 : Fin 4) 2 x = 0 ↔ x = 0 := by
    intro x
    rw [← show Equiv.swap (1 : Fin 4) 2 0 = 0 by decide]
    exact Equiv.apply_eq_iff_eq _
  ext i
  by_cases hi : i ∈ m
  · let im : ↑m := ⟨i, hi⟩
    by_cases hiX : i ∈ X <;> simp [mem_colorClass_at hi, middleSwapOn, hi, hiX, im, hswap]
  · simp [colorClass, hi]

theorem colorClass_middleSwapOn_three (m X : Finset ι) (c : ↑m → Fin 4) :
    colorClass m (middleSwapOn m X c) 3 = colorClass m c 3 := by
  have hswap : ∀ x : Fin 4, Equiv.swap (1 : Fin 4) 2 x = 3 ↔ x = 3 := by
    intro x
    rw [← show Equiv.swap (1 : Fin 4) 2 3 = 3 by decide]
    exact Equiv.apply_eq_iff_eq _
  ext i
  by_cases hi : i ∈ m
  · let im : ↑m := ⟨i, hi⟩
    by_cases hiX : i ∈ X <;> simp [mem_colorClass_at hi, middleSwapOn, hi, hiX, im, hswap]
  · simp [colorClass, hi]


theorem colorClass_middleSwapOn_one (m X : Finset ι) (c : ↑m → Fin 4)
    (hX : X ⊆ colorClass m c 1 ∪ colorClass m c 2) :
    colorClass m (middleSwapOn m X c) 1 = colorClass m c 1 ∆ X := by
  ext i
  by_cases hi : i ∈ m
  · let im : ↑m := ⟨i, hi⟩
    by_cases hiX : i ∈ X
    · have hmid := hX hiX
      simp only [Finset.mem_union] at hmid
      simp only [Finset.mem_symmDiff]
      simp [mem_colorClass_at hi, middleSwapOn, Equiv.swap_apply_def, hi, hiX, im] at hmid ⊢
      aesop
    · simp [mem_colorClass_at hi, middleSwapOn, hi, hiX, im, Finset.mem_symmDiff]
  · have hiX : i ∉ X := by
      intro h
      rcases Finset.mem_union.mp (hX h) with h1 | h2
      · exact hi (colorClass_subset m c 1 h1)
      · exact hi (colorClass_subset m c 2 h2)
    simp [colorClass, hi, hiX, Finset.mem_symmDiff]

theorem colorClass_middleSwapOn_two (m X : Finset ι) (c : ↑m → Fin 4)
    (hX : X ⊆ colorClass m c 1 ∪ colorClass m c 2) :
    colorClass m (middleSwapOn m X c) 2 = colorClass m c 2 ∆ X := by
  ext i
  by_cases hi : i ∈ m
  · let im : ↑m := ⟨i, hi⟩
    by_cases hiX : i ∈ X
    · have hmid := hX hiX
      simp only [Finset.mem_union] at hmid
      simp only [Finset.mem_symmDiff]
      simp [mem_colorClass_at hi, middleSwapOn, Equiv.swap_apply_def, hi, hiX, im] at hmid ⊢
      aesop
    · simp [mem_colorClass_at hi, middleSwapOn, hi, hiX, im, Finset.mem_symmDiff]
  · have hiX : i ∉ X := by
      intro h
      rcases Finset.mem_union.mp (hX h) with h1 | h2
      · exact hi (colorClass_subset m c 1 h1)
      · exact hi (colorClass_subset m c 2 h2)
    simp [colorClass, hi, hiX, Finset.mem_symmDiff]


end FourColor
end GrahamGHS
end StatMech
