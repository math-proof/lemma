module
import all Def.StatisticalMechanics.Code.Inequalities.PerOrbitCardClose
import all Def.StatisticalMechanics.Code.Walls.rc2_core.Part2
import all Def.StatisticalMechanics.Code.Walls.rc3_slabcardiffperkey.Part2
import all Def.StatisticalMechanics.Code.Walls.rc_core
import all Def.StatisticalMechanics.Code.Inequalities.PerOrbitCardClose.Part8
import all Def.StatisticalMechanics.Code.Inequalities.ReimerSwapInjClose
import all Def.StatisticalMechanics.Code.Walls.rc3_core.Part2
public import Theorem.StatisticalMechanics.Code.Walls.rc3_slabcardiffperkey.Part3
public import Theorem.StatisticalMechanics.Code.Walls.rc3_slabimgeqinter.Part2
public import Theorem.StatisticalMechanics.Code.Walls.rc3_doubledboxcount.Part2
public import Theorem.StatisticalMechanics.Code.Walls.rc3_hallforswapinjection
public import Theorem.StatisticalMechanics.Code.Walls.rc3_minimalwitnessencoded
public import Theorem.StatisticalMechanics.Code.Walls.rc2_core.Part3
public import Theorem.StatisticalMechanics.Code.Walls.rc2_dpairsdowndownmono
public import Theorem.StatisticalMechanics.Code.Walls.rc2_blendpoint
public import Def.StatisticalMechanics.Code.Walls.rc3_core.Part2
open Finset
open scoped FinsetFamily StatMech NNReal


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/rc3_core.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech ConfigSpace

variable {α : Type*} [Fintype α] [DecidableEq α]


theorem rc3_core_residue_iff_bridge : ReimerResidue ↔ rc_core_CountBoxBridge :=
  rc2_countBoxBridge_iff_slabCardAll.symm


theorem rc3_core_residue_iff_perKeyAll : ReimerResidue ↔ rc3_PerKeyAll :=
  rc3_perKeyAll_iff_slabCardAll.symm


theorem rc3_core_residue_iff_slabInjectionAll : ReimerResidue ↔ SlabInjectionAll := by
  constructor
  · intro h n A B; exact rc2_slabInjection_of_slabCard (h n A B)
  · intro h; exact rc2_slabCardAll_of_slabInjectionAll h


theorem rc3_core_reimerWprobCore_of_residue (h : ReimerResidue) : ReimerWprobCore :=
  reimer_wprob_core_of_slabCard h

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in


theorem rc3_core_reimer_inequality_of_residue (h : ReimerResidue) {E : Type*}
    [Fintype E] [DecidableEq E] {p : NNReal} (hp : p ≤ 1) (A B : Set (ConfigSpace E)) :
    (bernoulliProductMeasure (E := E) p hp).real (disjointOccurrence A B)
      ≤ (bernoulliProductMeasure (E := E) p hp).real A
        * (bernoulliProductMeasure (E := E) p hp).real B :=
  reimer_inequality_of_slabCard h hp A B


omit [Fintype α] [DecidableEq α] in


theorem rc3_core_slab_frozen {k : ConfigSpace α × ConfigSpace α} {ω : ConfigSpace α}
    (hk : ω ∈ rc2_slab k) (a : α) (hne : k.1 a = k.2 a) : ω a = k.1 a := by
  rw [rc2_mem_slab] at hk
  have hor := congrFun (congrArg Prod.fst hk) a
  simp only [orbitKey, poc_keyFlip, poc_flip,
    show (decide (k.1 a ≠ k.2 a)) = false by simp [hne],
    Bool.false_eq_true, if_false, Bool.or_self] at hor
  exact hor

omit [Fintype α] [DecidableEq α] in


theorem rc3_core_slab_differ_key {k : ConfigSpace α × ConfigSpace α} {ω : ConfigSpace α}
    (hk : ω ∈ rc2_slab k) (a : α) (hne : k.1 a ≠ k.2 a) :
    k.1 a = true ∧ k.2 a = false := by
  rw [rc2_mem_slab] at hk
  have hor := congrFun (congrArg Prod.fst hk) a
  have hand := congrFun (congrArg Prod.snd hk) a
  simp only [orbitKey, poc_keyFlip, poc_flip,
    show (decide (k.1 a ≠ k.2 a)) = true by simp [hne], if_true] at hor hand
  cases hw : ω a <;> simp_all

omit [Fintype α] [DecidableEq α] in


theorem rc3_core_slab_of_frozen {k : ConfigSpace α × ConfigSpace α} {ω : ConfigSpace α}
    (hvalid : ∀ a, k.1 a ≠ k.2 a → (k.1 a = true ∧ k.2 a = false))
    (hfroz : ∀ a, k.1 a = k.2 a → ω a = k.1 a) : ω ∈ rc2_slab k := by
  rw [rc2_mem_slab]
  apply Prod.ext <;> funext a <;> simp only [orbitKey, poc_keyFlip, poc_flip]
  · by_cases hne : k.1 a = k.2 a
    · simp only [show (decide (k.1 a ≠ k.2 a)) = false by simp [hne], Bool.false_eq_true,
        if_false, Bool.or_self]; exact hfroz a hne
    · obtain ⟨h1, h2⟩ := hvalid a hne
      simp only [show (decide (k.1 a ≠ k.2 a)) = true by simp [hne], if_true]
      cases hw : ω a <;> simp_all
  · by_cases hne : k.1 a = k.2 a
    · simp only [show (decide (k.1 a ≠ k.2 a)) = false by simp [hne], Bool.false_eq_true,
        if_false, Bool.and_self]; rw [hfroz a hne, hne]
    · obtain ⟨h1, h2⟩ := hvalid a hne
      simp only [show (decide (k.1 a ≠ k.2 a)) = true by simp [hne], if_true]
      cases hw : ω a <;> simp_all

omit [Fintype α] [DecidableEq α] in


theorem rc3_core_orbitKey_valid (p : ConfigSpace α × ConfigSpace α) (a : α)
    (hne : (orbitKey p).1 a ≠ (orbitKey p).2 a) :
    (orbitKey p).1 a = true ∧ (orbitKey p).2 a = false := by
  simp only [orbitKey] at hne ⊢
  revert hne; cases p.1 a <;> cases p.2 a <;> simp


end StatMech.Walls
