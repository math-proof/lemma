module
import all Def.StatisticalMechanics.Code.Walls.gc5_bracketsign
import all Def.StatisticalMechanics.Code.Ising.AizenmanBarsky.Part3
import all Def.StatisticalMechanics.Code.Ising.AizenmanBarsky.Part4
import all Def.StatisticalMechanics.Code.Ising.AizenmanBarsky.Part5
import all Def.StatisticalMechanics.Code.Ising.GKS.Part5
import all Def.StatisticalMechanics.Code.Ising.TwoCurrentProbBound
import all Def.StatisticalMechanics.Code.Walls.gc5_core
import all Def.StatisticalMechanics.Code.Walls.gc_core.Part2
import all Def.StatisticalMechanics.Code.Walls.ghc_urselleqgap
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.gc_core.Part2
public import Theorem.StatisticalMechanics.Code.Walls.gc5_ensembleurselleq
public import Theorem.StatisticalMechanics.Code.Walls.gc5_ensembleprob
public import Theorem.StatisticalMechanics.Code.Walls.gc5_bracketsign
public import Theorem.StatisticalMechanics.Code.Walls.gc5_eqswi
public import Theorem.StatisticalMechanics.Code.Ising.EnsembleGHS
public import Def.StatisticalMechanics.Code.Walls.gc5_core
open Finset BigOperators SimpleGraph Set Classical
open scoped symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.openClassical false
set_option maxHeartbeats 1600000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/gc5_core.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech.Ising StatMech.Sharpness

open StatMech.Walls.GhcEqGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]


theorem gc5_core_signDominance_of_familyRealise (β h : ℝ) (o : V)
    (hfr : gc5_FamilyRealise G β h o) :
    GHSSignDominance G β h o := by
  intro x y hox hoy hxy
  obtain ⟨J, μ, M, B, o', x', y', hβ, hJ, hμ, heq⟩ := hfr x y hox hoy hxy
  rw [heq]
  exact gc5_core_u3_nonpos G β J hβ hJ M B o' x' y' hμ


theorem gc5_core_ursell_nonpos_of_familyRealise (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h) (o : V)
    (hfr : gc5_FamilyRealise G β h o) (x y : V) :
    eg_ursell3 G β h o x y ≤ 0 :=
  gc5_core_ursell_nonpos_of_signDominance G β h hβ hh o
    (gc5_core_signDominance_of_familyRealise G β h o hfr) x y


theorem gc5_core_ghs_concavity_of_familyRealise (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h) (o : V)
    (hfr : gc5_FamilyRealise G β h o) :
    GHSThreePointSym G β h o :=
  gc5_core_ghs_concavity_of_signDominance G β h hβ hh o
    (gc5_core_signDominance_of_familyRealise G β h o hfr)


theorem gc5_core_sharpness_of_familyRealise (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h) (o : V) (J : ℝ)
    (hfr : gc5_FamilyRealise G β h o)
    (hfactor : ∑ e ∈ G.edgeFinset, ghsBoundSym G β h o e
        = J * (isingExpectation G β h (fun s => spin s o)) * susceptibility G β h o) :
    bondEnergySusceptibility G β h o
      ≤ J * (isingExpectation G β h (fun s => spin s o)) * susceptibility G β h o :=
  gc5_core_aizenman_barsky_of_signDominance G β h hβ hh o J
    (gc5_core_signDominance_of_familyRealise G β h o hfr) hfactor


theorem gc5_familyRealise_degenerate (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h) (x y : V) (hxy : x ≠ y) :
    ∃ μ : ℝ, 0 ≤ μ ∧ eg_ursell3 G β h x x y = -2 * μ * 1 := by
  refine ⟨isingExpectation G β h (fun s => spin s x) * cov2 G β h x y, ?_, ?_⟩
  · exact mul_nonneg (expectation_spin_nonneg G β h hβ hh x) (cov2_nonneg G β h hβ hh x y hxy)
  · rw [ghc_ursell_degenerate]; ring


theorem gc5_familyRealise_bracket_surjective {μ t : ℝ} (hμ : 0 ≤ μ) (hlo : -2 * μ ≤ t)
    (hhi : t ≤ 0) :
    ∃ P : ℝ, 0 ≤ P ∧ P ≤ 1 ∧ -2 * μ * P = t := by
  obtain ⟨P, hP0, hP1, hbr⟩ := gc5_bracket_free_range hμ hlo hhi
  exact ⟨P, hP0, hP1, hbr⟩


theorem gc5_core_bracket_free_endpoints (μ : ℝ) :
    (-2 * μ * (1 : ℝ) = -2 * μ) ∧ (-2 * μ * (0 : ℝ) = 0) := by
  constructor <;> ring


theorem gc5_core_consistent (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e)
    (M : Finset (Ising.Current V)) (B : Finset V) (o x y : V) {μ : ℝ} (hμ : 0 ≤ μ) :
    (-2 * μ * tcp_allConnProb G β J M B o x y ≤ 0)
      ∧ tcp_allConnProb G β J M B o x y ≤ 1 :=
  ⟨egh_u3_nonpos G β J hβ hJ M B o x y μ hμ,
   egh_ensemble_prob_le_one G β J hβ hJ M B o x y⟩

end StatMech.Walls
