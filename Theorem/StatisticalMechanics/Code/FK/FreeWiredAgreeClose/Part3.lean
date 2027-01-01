module
import all Def.StatisticalMechanics.Code.FK.FreeWiredAgreeClose
import all Def.StatisticalMechanics.Code.FK.FreeWiredAgreeClose.Part2
import all Def.StatisticalMechanics.Code.FK.FreeIVErgodicClose
public import Theorem.StatisticalMechanics.Code.FK.FreeIVErgodicClose.Part2
public import Theorem.StatisticalMechanics.Code.FK.EdgeConfigZ.Part15
public import Theorem.StatisticalMechanics.Code.FK.FKUniquenessSkeleton.Part3
public import Theorem.StatisticalMechanics.Code.FK.SecantClose.Part3
public import Theorem.StatisticalMechanics.Code.FK.CylinderDecayClose.Part6
public import Theorem.StatisticalMechanics.Code.FK.FKTwoBoxDecoupling.Part2
public import Theorem.StatisticalMechanics.Code.FK.CrossBoxGeneralKeystone.Part3
public import Theorem.StatisticalMechanics.Code.FK.FKLimitsErgodicUncond
public import Def.StatisticalMechanics.Code.FK.FreeWiredAgreeClose.Part2
open MeasureTheory Filter Topology Set
open StatMech.ConfigSpace StatMech.Lattice
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/FreeWiredAgreeClose.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

open ConfigSpace

variable {d : ℕ}


theorem fwa_badP_countable (hd : 1 ≤ d) : (fwa_badP d).Countable :=
  Set.countable_iUnion (fun N =>
    (fwa_badTilt_countable hd (Nat.le_add_left 1 N)).image _)


theorem fwa_box_agree (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hbad : p ∉ fwa_badP d)
    {N : ℕ} (hN : 1 ≤ N) {A : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hA : IsIncreasing A) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' A)
      = (wiredInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' A) := by
  rw [← fwa_eventMassProb_free_at_p, ← fwa_eventMassProb_wired_at_p]
  by_contra hne
  apply hbad
  rw [fwa_badP, Set.mem_iUnion]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact ⟨M, fsc_logit p, ⟨A, hA, hne⟩, fsc_logistic_logit hp hp1⟩


theorem fwa_multiOpen_agree (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hbad : p ∉ fwa_badP d) (T : Finset (Sym2 (Site d))) :
    (freeInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
      = (wiredInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T) := by
  obtain ⟨N₀, t₀, hT⟩ := cdc_finset_in_box T
  set m := max N₀ 1 with hm
  have hN₀m : N₀ ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := le_max_right _ _
  set t₁ := t₀.image (Sym2.map (boxVertInclLE d hN₀m)) with ht₁
  have hTm : T = t₁.image (edgeIncl d m) := by
    rw [hT, ht₁]; exact fwa_rerealise hN₀m t₀
  have hev : fmu_multiOpen T = boxRestrict d m ⁻¹' (cdc_boxMultiOpenEvent m t₁) := by
    rw [hTm, ftb_fmu_eq_cdc_multiOpen, cdc_multiOpenEvent_image_eq_boxRestrict m t₁]
  rw [hev]
  exact fwa_box_agree hd hp hp1 hbad hm1 (cdc_boxMultiOpenEvent_isIncreasing m t₁)


theorem fwa_FreeWiredAgree (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hbad : p ∉ fwa_badP d) :
    fie_FreeWiredAgree (d := d) hp hp1 := by
  refine ⟨fun T => fwa_multiOpen_agree hd hp hp1 hbad T, fun g T T' => ?_⟩
  rw [ftb_cross_eq_multiOpen g T T']
  exact fwa_multiOpen_agree hd hp hp1 hbad _


theorem fwa_freeIV_isErgodic (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hbad : p ∉ fwa_badP d) :
    IsErgodic (G := Multiplicative (Site d))
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) :=
  fie_freeIV_isErgodic_of_agree hd hp hp1 (fwa_FreeWiredAgree hd hp hp1 hbad)


theorem fwa_fk_limits (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hbad : p ∉ fwa_badP d) :
    (∀ (N : ℕ) {S : Set (ConfigSpace (Sym2 (boxVerts d N)))}, IsIncreasing S →
        Tendsto (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0:ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S)) atTop
          (𝓝 ((freeInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S))))
    ∧ (∀ (N : ℕ) {S : Set (ConfigSpace (Sym2 (boxVerts d N)))}, IsIncreasing S →
        Tendsto (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0:ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S)) atTop
          (𝓝 ((wiredInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S))))
    ∧ IsTranslationInvariant (G := Multiplicative (Site d))
        (freeInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d))))
    ∧ IsTranslationInvariant (G := Multiplicative (Site d))
        (wiredInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d))))
    ∧ IsErgodic (G := Multiplicative (Site d))
        (freeInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d))))
    ∧ IsErgodic (G := Multiplicative (Site d))
        (wiredInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
          : Measure (ConfigSpace (Sym2 (Site d))))
    ∧ (∀ (N : ℕ) {S : Set (ConfigSpace (Sym2 (boxVerts d N)))}, IsIncreasing S →
        (freeInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S)
          ≤ (wiredInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d N ⁻¹' S)) :=
  feu_fk_limits_of_freeErg d hd hp hp1 (fwa_freeIV_isErgodic hd hp hp1 hbad)


theorem fwa_Ioo_not_countable : ¬ (Set.Ioo (0:ℝ) 1).Countable := by
  intro h
  rw [Set.countable_coe_iff.symm] at h
  have hlt : Cardinal.aleph0 < Cardinal.mk (Set.Ioo (0:ℝ) 1) := by
    rw [Cardinal.mk_Ioo_real (by norm_num : (0:ℝ) < 1)]
    exact Cardinal.aleph0_lt_continuum
  exact absurd (Cardinal.mk_le_aleph0_iff.mpr h) (not_le.mpr hlt)


theorem fwa_exists_good (hd : 1 ≤ d) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p ∉ fwa_badP d := by
  have hne : (Set.Ioo (0:ℝ) 1 \ fwa_badP d).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hcon
    exact fwa_Ioo_not_countable ((fwa_badP_countable hd).mono hcon)
  obtain ⟨p, hpmem, hpbad⟩ := hne
  exact ⟨p, hpmem.1, hpmem.2, hpbad⟩

end FK
end StatMech
