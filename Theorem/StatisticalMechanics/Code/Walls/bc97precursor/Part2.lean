module
import all Def.StatisticalMechanics.Code.Walls.bc97precursor.Part2
import all Def.StatisticalMechanics.Code.Walls.bc89genuinetrifae
import all Def.StatisticalMechanics.Code.Walls.bc97precursor
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.bc96singlesiterewiring
public import Def.StatisticalMechanics.Code.Walls.bc97precursor.Part2
open Set SimpleGraph Finset MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open StatMech StatMech.Lattice StatMech.ConfigSpace
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.multiGoal false
set_option maxRecDepth 4000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bc97precursor.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech.Percolation

variable {d : ℕ}


theorem bc97_precursor_subset_force_genuineTrif (a₁ a₂ a₃ x₁ x₂ x₃ : Site d) :
    bc97_SingleSitePrecursor d a₁ a₂ a₃ x₁ x₂ x₃ ⊆
      (fun ω => forceOpenFinset {s((0 : Site d), a₁), s(0, a₂), s(0, a₃)} ω)
        ⁻¹' {ω | bc89_GenuineTrif d ω 0} := by
  rintro ω ⟨hadj, hconn, hinf, hdist⟩
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  exact bc97_forceOrigin_genuineTrif ω hadj hconn hinf hdist


theorem bc97_close_a (μ : Measure (ConfigSpace (Sym2 (Site d)))) [IsProbabilityMeasure μ]
    (hfe : HasFiniteEnergyMerge μ)
    (hroute : 0 < μ {ω | numInfiniteClusters d ω = ⊤} →
      ∃ a₁ a₂ a₃ x₁ x₂ x₃ : Site d,
        0 < μ (bc97_SingleSitePrecursor d a₁ a₂ a₃ x₁ x₂ x₃)) :
    bc95_SingleSiteRewiring μ := by
  refine bc96_singleSiteRewiring_of_precursor μ hfe ?_
  intro hpos
  obtain ⟨a₁, a₂, a₃, x₁, x₂, x₃, hpre⟩ := hroute hpos
  exact ⟨{s((0 : Site d), a₁), s(0, a₂), s(0, a₃)}, _, hpre,
    bc97_precursor_subset_force_genuineTrif a₁ a₂ a₃ x₁ x₂ x₃⟩


theorem bc97_bk_from_route (μ : Measure (ConfigSpace (Sym2 (Site d)))) [IsProbabilityMeasure μ]
    (hfe : HasFiniteEnergyMerge μ)
    (hprob0 : μ {ω | bc89_GenuineTrif d ω 0} = 0)
    (hroute : 0 < μ {ω | numInfiniteClusters d ω = ⊤} →
      ∃ a₁ a₂ a₃ x₁ x₂ x₃ : Site d,
        0 < μ (bc97_SingleSitePrecursor d a₁ a₂ a₃ x₁ x₂ x₃)) :
    μ {ω | numInfiniteClusters d ω = ⊤} = 0 :=
  bc95_bk_from_residues μ hprob0 (bc97_close_a μ hfe hroute)


theorem bc97_full_count_of_global_harmbox (ω : ConfigSpace (Sym2 (Site d))) (n : ℕ) (hn : 1 ≤ n)
    (hcanon : ∀ x, x ∈ box d n → IsTrifurcation d ω x → bc89_GenuineTrif d ω x)
    (harmbox : ∀ x, x ∈ box d n → IsTrifurcation d ω x →
      ∀ a, (openSubgraph d ω).Adj x a → (cluster d (removeSite x ω) a).Infinite → a ∈ box d n) :
    bc89_genuineTcount ω n ≤ boxSV_boundaryCard d n :=
  bc90_genuineTcount_le_boundary_of_genuine_armsInBox ω n hn hcanon harmbox


theorem bc97_upperLines_boundary_count_zero (n : ℕ) :
    (bc97_boundaryGenuineFinset bc60_upperLines n).card = 0 ∧
    (bc97_interiorGenuineFinset bc60_upperLines n).card = 0 := by
  classical
  have h0 : bc89_genuineTrifFinset bc60_upperLines n = ∅ := by
    have := bc89_upperLines_genuineTcount_zero n
    rw [bc89_genuineTcount, Finset.card_eq_zero] at this
    exact this
  constructor
  · rw [bc97_boundaryGenuineFinset, h0, Finset.filter_empty, Finset.card_empty]
  · rw [bc97_interiorGenuineFinset, h0, Finset.filter_empty, Finset.card_empty]


theorem bc97_status :
    
    (∀ (ω : ConfigSpace (Sym2 (Site 2))) {a₁ a₂ a₃ x₁ x₂ x₃ : Site 2},
      ((hypercubicLattice 2).Adj 0 a₁ ∧ (hypercubicLattice 2).Adj 0 a₂ ∧
        (hypercubicLattice 2).Adj 0 a₃) →
      (Connected 2 (removeSite 0 ω) a₁ x₁ ∧ Connected 2 (removeSite 0 ω) a₂ x₂ ∧
        Connected 2 (removeSite 0 ω) a₃ x₃) →
      ((cluster 2 (removeSite 0 ω) x₁).Infinite ∧ (cluster 2 (removeSite 0 ω) x₂).Infinite ∧
        (cluster 2 (removeSite 0 ω) x₃).Infinite) →
      (cluster 2 (removeSite 0 ω) x₁ ≠ cluster 2 (removeSite 0 ω) x₂ ∧
        cluster 2 (removeSite 0 ω) x₁ ≠ cluster 2 (removeSite 0 ω) x₃ ∧
        cluster 2 (removeSite 0 ω) x₂ ≠ cluster 2 (removeSite 0 ω) x₃) →
      bc89_GenuineTrif 2 (forceOpenFinset {s((0 : Site 2), a₁), s(0, a₂), s(0, a₃)} ω) 0) ∧
    
    (∀ (μ : Measure (ConfigSpace (Sym2 (Site 2)))) [IsProbabilityMeasure μ],
      HasFiniteEnergyMerge μ →
      (0 < μ {ω | numInfiniteClusters 2 ω = ⊤} →
        ∃ a₁ a₂ a₃ x₁ x₂ x₃ : Site 2,
          0 < μ (bc97_SingleSitePrecursor 2 a₁ a₂ a₃ x₁ x₂ x₃)) →
      bc95_SingleSiteRewiring μ) ∧
    
    (∀ (μ : Measure (ConfigSpace (Sym2 (Site 2)))) [IsProbabilityMeasure μ],
      HasFiniteEnergyMerge μ → μ {ω | bc89_GenuineTrif 2 ω 0} = 0 →
      (0 < μ {ω | numInfiniteClusters 2 ω = ⊤} →
        ∃ a₁ a₂ a₃ x₁ x₂ x₃ : Site 2,
          0 < μ (bc97_SingleSitePrecursor 2 a₁ a₂ a₃ x₁ x₂ x₃)) →
      μ {ω | numInfiniteClusters 2 ω = ⊤} = 0) ∧
    
    (∀ (ω : ConfigSpace (Sym2 (Site 2))) (n : ℕ),
      (bc97_boundaryGenuineFinset ω n).card ≤ boxSV_boundaryCard 2 n) ∧
    
    (∀ (ω : ConfigSpace (Sym2 (Site 2))) (n : ℕ),
      bc89_genuineTcount ω n ≤ (bc97_interiorGenuineFinset ω n).card + boxSV_boundaryCard 2 n) ∧
    
    (∀ (ω : ConfigSpace (Sym2 (Site 2))) (n : ℕ), 1 ≤ n →
      (∀ x, x ∈ box 2 n → IsTrifurcation 2 ω x → bc89_GenuineTrif 2 ω x) →
      (∀ x, x ∈ box 2 n → IsTrifurcation 2 ω x →
        ∀ a, (openSubgraph 2 ω).Adj x a → (cluster 2 (removeSite x ω) a).Infinite → a ∈ box 2 n) →
      bc89_genuineTcount ω n ≤ boxSV_boundaryCard 2 n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω a₁ a₂ a₃ x₁ x₂ x₃ hadj hconn hinf hdist
    exact bc97_forceOrigin_genuineTrif ω hadj hconn hinf hdist
  · intro μ _ hfe hroute; exact bc97_close_a μ hfe hroute
  · intro μ _ hfe hprob0 hroute; exact bc97_bk_from_route μ hfe hprob0 hroute
  · intro ω n; exact bc97_boundary_genuineCount_le ω n
  · intro ω n; exact bc97_genuineCount_le_interior_plus_boundary ω n
  · intro ω n hn hcanon harmbox; exact bc97_full_count_of_global_harmbox ω n hn hcanon harmbox

end StatMech.Walls
