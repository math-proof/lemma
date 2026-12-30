module
import all Def.StatisticalMechanics.Code.FK.FKDisjointBoxReduce
import all Def.StatisticalMechanics.Code.FK.FKMixingUpperClose
import all Def.StatisticalMechanics.Code.FK.FKTwoBoxDecoupling
import all Def.StatisticalMechanics.Code.FK.InfiniteVolume.Part9
public import Theorem.StatisticalMechanics.Code.FK.FKDisjointBoxDomainMarkov.Part3
public import Theorem.StatisticalMechanics.Code.FK.FKTwoBoxDecoupling.Part2
public import Theorem.StatisticalMechanics.Code.FK.WiredDomChain.Part4
public import Theorem.StatisticalMechanics.Code.FK.IvProperties
public import Def.StatisticalMechanics.Code.FK.FKDisjointBoxReduce
open MeasureTheory Filter Topology Set SimpleGraph
open StatMech.ConfigSpace StatMech.Lattice
open scoped BigOperators
set_option linter.unusedSectionVars false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/FKDisjointBoxReduce.lean -/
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


theorem fdb_finiteBoxDisjointProductDom_of_boxCap {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hcap : fdb_BoxConditionalProductCap (d := d) hp hp1) :
    ftb_FiniteBoxDisjointProductDom hp hp1
      (fun m => (wiredFiniteMeasure d m hp hp1 (by norm_num : (0:ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d))))) := by
  intro P N
  obtain ⟨g, hg⟩ := hcap P N
  refine ⟨g, hg.mono fun m hm => ?_⟩
  intro T hT T' hT'
  obtain ⟨F, S_A, S_B, C', hC'dec, hcross, hmeasAB, hmeasB, hSAinc, hSBout, hCC', hαnn,
    hαcap, hBcap⟩ := hm T hT T' hT'
  
  set α := (wiredFiniteMeasure d N hp hp1 (by norm_num : (0:ℝ) < 2)
      : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T) with hαdef
  
  have hcrossmass : (wiredFiniteMeasure d m hp hp1 (by norm_num : (0:ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real
          (fmu_multiOpen T ∩
            (shift g : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
              ⁻¹' fmu_multiOpen T')
      = ∑ ω : ConfigSpace (Sym2 (boxVerts d m)),
          (S_A ∩ S_B).indicator (fun _ => (1:ℝ)) ω
            * bcProb (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) p 2 ω := by
    rw [hcross, fdb_boxMass_eq_bcProb_sum m hp hp1 (S_A ∩ S_B) hmeasAB]
  
  have hBmass : (wiredFiniteMeasure d m hp hp1 (by norm_num : (0:ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d m ⁻¹' S_B)
      = ∑ ω : ConfigSpace (Sym2 (boxVerts d m)),
          S_B.indicator (fun _ => (1:ℝ)) ω
            * bcProb (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) p 2 ω :=
    fdb_boxMass_eq_bcProb_sum m hp hp1 S_B hmeasB
  
  have hdecouple :
      (∑ ω : ConfigSpace (Sym2 (boxVerts d m)),
          (S_A ∩ S_B).indicator (fun _ => (1:ℝ)) ω
            * bcProb (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) p 2 ω)
        ≤ α * (∑ ω : ConfigSpace (Sym2 (boxVerts d m)),
            S_B.indicator (fun _ => (1:ℝ)) ω
              * bcProb (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) p 2 ω) :=
    bcProb_disjoint_product_dom_wired (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) hp hp1
      (by norm_num : (1:ℝ) ≤ 2) C' hCC' hSAinc hSBout hαnn hαcap
  
  rw [hcrossmass]
  calc (∑ ω : ConfigSpace (Sym2 (boxVerts d m)),
          (S_A ∩ S_B).indicator (fun _ => (1:ℝ)) ω
            * bcProb (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) p 2 ω)
      ≤ α * (∑ ω : ConfigSpace (Sym2 (boxVerts d m)),
            S_B.indicator (fun _ => (1:ℝ)) ω
              * bcProb (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) p 2 ω) := hdecouple
    _ = α * (wiredFiniteMeasure d m hp hp1 (by norm_num : (0:ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d m ⁻¹' S_B) := by
          rw [hBmass]
    _ ≤ α * (wiredFiniteMeasure d N hp hp1 (by norm_num : (0:ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T') :=
          mul_le_mul_of_nonneg_left hBcap hαnn


theorem fmu_multiOpen_empty : fmu_multiOpen (∅ : Finset (Sym2 (Site d))) = Set.univ := by
  ext ω; simp [fmu_multiOpen]

theorem fdb_wiredMeasure_real_univ (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (wiredFiniteMeasure d n hp hp1 (by norm_num : (0:ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))).real Set.univ = 1 := by
  rw [Measure.real, measure_univ]; simp


theorem fdb_boxConditionalProductCap_nonvacuous {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (N : ℕ) :
    ∃ g : Multiplicative (Site d), ∀ᶠ m in atTop,
      ∃ (F : Finset (Sym2 (boxVerts d m)))
        (S_A S_B : Set (ConfigSpace (Sym2 (boxVerts d m))))
        (C' : SimpleGraph (boxVerts d m)) (_ : DecidableRel C'.Adj),
        (fmu_multiOpen (∅ : Finset (Sym2 (Site d))) ∩
          (shift (1 : Multiplicative (Site d))
            : ConfigSpace (Sym2 (Site d)) → ConfigSpace (Sym2 (Site d)))
            ⁻¹' fmu_multiOpen (∅ : Finset (Sym2 (Site d))))
            = boxRestrict d m ⁻¹' (S_A ∩ S_B) ∧
        MeasurableSet (boxRestrict d m ⁻¹' (S_A ∩ S_B)) ∧
        MeasurableSet (boxRestrict d m ⁻¹' S_B) ∧
        IsIncreasing S_A ∧
        DependsOnOutside F S_B ∧
        boundaryCliqueGraph (boxBoundary d m) ≤ C' ∧
        (0 ≤ (wiredFiniteMeasure d N hp hp1 (by norm_num : (0:ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real
              (fmu_multiOpen (∅ : Finset (Sym2 (Site d))))) ∧
        (∀ ψ ∈ fibreReps F,
          (∑ ρ, (Set.univ : Set (ConfigSpace (Sym2 (boxVerts d m)))).indicator (fun _ => (1:ℝ)) ρ
              * condBcProb (boxGraph d m) C' p 2 F ψ ρ)
            ≤ (wiredFiniteMeasure d N hp hp1 (by norm_num : (0:ℝ) < 2)
                : Measure (ConfigSpace (Sym2 (Site d)))).real
                  (fmu_multiOpen (∅ : Finset (Sym2 (Site d))))) ∧
        ((wiredFiniteMeasure d m hp hp1 (by norm_num : (0:ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d m ⁻¹' S_B)
          ≤ (wiredFiniteMeasure d N hp hp1 (by norm_num : (0:ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real
                (fmu_multiOpen (∅ : Finset (Sym2 (Site d))))) := by
  refine ⟨1, Filter.Eventually.of_forall (fun m => ?_)⟩
  refine ⟨∅, Set.univ, Set.univ, boundaryCliqueGraph (boxBoundary d m), inferInstance, ?_, ?_, ?_,
    ?_, ?_, le_refl _, ?_, ?_, ?_⟩
  · 
    rw [fmu_multiOpen_empty, Set.preimage_univ, Set.inter_univ, Set.inter_univ,
      Set.preimage_univ]
  · rw [Set.inter_univ, Set.preimage_univ]; exact MeasurableSet.univ
  · rw [Set.preimage_univ]; exact MeasurableSet.univ
  · exact fun _ _ _ ha => ha
  · exact fun _ _ _ => Iff.rfl
  · rw [fmu_multiOpen_empty, fdb_wiredMeasure_real_univ]; norm_num
  · intro ψ _
    rw [fmu_multiOpen_empty, fdb_wiredMeasure_real_univ]
    
    have : (∑ ρ, (Set.univ : Set (ConfigSpace (Sym2 (boxVerts d m)))).indicator (fun _ => (1:ℝ)) ρ
        * condBcProb (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) p 2 ∅ ψ ρ)
        = ∑ ρ, condBcProb (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m)) p 2 ∅ ψ ρ := by
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      rw [Set.indicator_of_mem (Set.mem_univ ρ), one_mul]
    rw [this, condBcProb_sum_eq_one (boxGraph d m) (boundaryCliqueGraph (boxBoundary d m))
      hp hp1 (by norm_num) ∅ ψ]
  · rw [Set.preimage_univ, fmu_multiOpen_empty, fdb_wiredMeasure_real_univ,
      fdb_wiredMeasure_real_univ]


theorem fdb_wiredIV_isErgodic_of_boxCap {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hcap : fdb_BoxConditionalProductCap (d := d) hp hp1) :
    IsErgodic (G := Multiplicative (Site d))
      (wiredInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) :=
  ftb_wiredIV_isErgodic_of_finiteBoxDisjointProductDom hp hp1
    (fdb_finiteBoxDisjointProductDom_of_boxCap hp hp1 hcap)

end FK
end StatMech
