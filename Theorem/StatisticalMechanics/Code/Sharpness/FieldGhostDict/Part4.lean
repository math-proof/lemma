module
import all Def.StatisticalMechanics.Code.Ising.GKS.Part4
import all Def.StatisticalMechanics.Code.Ising.GKS.Part5
import all Def.StatisticalMechanics.Code.Sharpness.CurrentRep.Part2
import all Def.StatisticalMechanics.Code.Sharpness.CurrentRep.Part3
import all Def.StatisticalMechanics.Code.Sharpness.CurrentRep.Part4
import all Def.StatisticalMechanics.Code.Sharpness.FieldGhostDict.Part2
import all Def.StatisticalMechanics.Code.Sharpness.FieldGhostDict.Part4
import all Def.StatisticalMechanics.Code.Sharpness.FluxEdgeCopyBridge.Part3
import all Def.StatisticalMechanics.Code.Sharpness.RandomCurrent.Part8
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Foundations.ConfigSpace
public import Theorem.StatisticalMechanics.Code.Ising.GKS.Part5
public import Theorem.StatisticalMechanics.Code.Sharpness.CurrentRep.Part5
public import Theorem.StatisticalMechanics.Code.Sharpness.RandomCurrent.Part10
public import Theorem.StatisticalMechanics.Code.Sharpness.GhostCurrentRep
public import Def.StatisticalMechanics.Code.Sharpness.FieldGhostDict.Part4
open Finset SimpleGraph
open scoped symmDiff
open StatMech StatMech.Ising StatMech.Sharpness
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 800000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Sharpness/FieldGhostDict.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Sharpness

namespace FieldGhostDict

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]


@[simp] theorem someEmb_apply (x : V) : someEmb x = some x := by
  unfold someEmb
  rfl


theorem sum_option_config (f : (Option V → Bool) → ℝ) :
    (∑ s : Option V → Bool, f s)
      = ∑ b : Bool, ∑ τ : V → Bool, f (fun a => Option.rec b τ a) := by
  rw [← Equiv.sum_comp Equiv.piOptionEquivProd.symm f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun τ _ => ?_))
  congr 1


theorem split_some (b : Bool) (τ : V → Bool) (x : V) :
    (fun z => (fun a => Option.rec b τ a : Option V → Bool) (some z)) x = τ x := rfl


theorem split_ghost_spin (b : Bool) (τ : V → Bool) :
    spin (fun a => Option.rec b τ a : Option V → Bool) none = StatMech.Ising.spinB b := rfl


theorem spinProd_map_some (A : Finset V) (b : Bool) (τ : V → Bool) :
    spinProd (A.map someEmb) (fun a => Option.rec b τ a : Option V → Bool) = spinProd A τ := by
  unfold spinProd
  rw [Finset.prod_map]
  rfl


theorem spinProd_insert_none_map_some (A : Finset V) (b : Bool) (τ : V → Bool) :
    spinProd (insert none (A.map someEmb))
        (fun a => Option.rec b τ a : Option V → Bool)
      = StatMech.Ising.spinB b * spinProd A τ := by
  unfold spinProd
  rw [Finset.prod_insert (by simp [someEmb]), Finset.prod_map]
  rfl


theorem fgd_partitionJ_ghost_eq (β h : ℝ) :
    partitionJ (withGhost G) β (ghostCoupling h β (fun _ => 1)) = 2 * isingZ G β h := by
  unfold partitionJ
  rw [sum_option_config]
  have hb : ∀ b : Bool,
      (∑ τ : V → Bool, boltzmannJ (withGhost G) β (ghostCoupling h β (fun _ => 1))
          (fun a => Option.rec b τ a))
        = ∑ τ : V → Bool, isingWeight G β (h * StatMech.Ising.spinB b) τ := by
    intro b
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [fgd_ghost_weight_eq, split_ghost_spin]
  rw [Fintype.sum_bool, hb, hb]
  show (∑ τ : V → Bool, isingWeight G β (h * StatMech.Ising.spinB true) τ)
      + (∑ τ : V → Bool, isingWeight G β (h * StatMech.Ising.spinB false) τ) = _
  have hfalse : StatMech.Ising.spinB false = -1 := rfl
  have htrue : StatMech.Ising.spinB true = 1 := rfl
  rw [hfalse, htrue, mul_neg_one, mul_one]
  show isingZ G β h + isingZ G β (-h) = 2 * isingZ G β h
  rw [fgd_isingZ_neg]; ring


theorem fgd_num_ghost_eq (β h : ℝ) (A : Finset V) (hA : Even A.card) :
    (∑ s : ConfigSpace (Option V), spinProd (A.map someEmb) s
        * boltzmannJ (withGhost G) β (ghostCoupling h β (fun _ => 1)) s)
      = 2 * ∑ τ : ConfigSpace V, spinProd A τ * isingWeight G β h τ := by
  rw [sum_option_config]
  have hb : ∀ b : Bool,
      (∑ τ : V → Bool, spinProd (A.map someEmb) (fun a => Option.rec b τ a)
          * boltzmannJ (withGhost G) β (ghostCoupling h β (fun _ => 1)) (fun a => Option.rec b τ a))
        = ∑ τ : V → Bool, spinProd A τ * isingWeight G β (h * StatMech.Ising.spinB b) τ := by
    intro b
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [fgd_ghost_weight_eq, split_ghost_spin, spinProd_map_some]
  rw [Fintype.sum_bool, hb, hb]
  show (∑ τ : V → Bool, spinProd A τ * isingWeight G β (h * StatMech.Ising.spinB true) τ)
      + (∑ τ : V → Bool, spinProd A τ * isingWeight G β (h * StatMech.Ising.spinB false) τ) = _
  have hfalse : StatMech.Ising.spinB false = -1 := rfl
  have htrue : StatMech.Ising.spinB true = 1 := rfl
  rw [hfalse, htrue, mul_neg_one, mul_one]
  rw [fgd_num_neg_even G β h A hA]; ring


theorem fgd_num_ghost_eq_odd (β h : ℝ) (A : Finset V) (hA : Odd A.card) :
    (∑ s : ConfigSpace (Option V), spinProd (insert none (A.map someEmb)) s
        * boltzmannJ (withGhost G) β (ghostCoupling h β (fun _ => 1)) s)
      = 2 * ∑ τ : ConfigSpace V, spinProd A τ * isingWeight G β h τ := by
  rw [sum_option_config]
  have hb : ∀ b : Bool,
      (∑ τ : V → Bool,
          spinProd (insert none (A.map someEmb)) (fun a => Option.rec b τ a)
            * boltzmannJ (withGhost G) β (ghostCoupling h β (fun _ => 1))
                (fun a => Option.rec b τ a))
        = ∑ τ : V → Bool,
            (StatMech.Ising.spinB b * spinProd A τ)
              * isingWeight G β (h * StatMech.Ising.spinB b) τ := by
    intro b
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [fgd_ghost_weight_eq, split_ghost_spin, spinProd_insert_none_map_some]
  rw [Fintype.sum_bool, hb, hb]
  have hfalse : StatMech.Ising.spinB false = -1 := rfl
  have htrue : StatMech.Ising.spinB true = 1 := rfl
  simp only [hfalse, htrue, mul_neg_one, mul_one, one_mul, neg_one_mul]
  rw [show (∑ τ : V → Bool, -spinProd A τ * isingWeight G β (-h) τ)
      = -∑ τ : V → Bool, spinProd A τ * isingWeight G β (-h) τ by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun τ _ => by ring)]
  rw [fgd_num_neg_odd G β h A hA]
  ring


theorem fgd_expectationJ_ghost_eq (β h : ℝ) (A : Finset V) (hA : Even A.card) :
    expectationJ (withGhost G) β (ghostCoupling h β (fun _ => 1)) (A.map someEmb)
      = isingExpectation G β h (spinProd A) := by
  unfold expectationJ isingExpectation isingProb
  rw [fgd_partitionJ_ghost_eq]
  rw [fgd_num_ghost_eq G β h A hA]
  rw [show (∑ s : ConfigSpace V, isingWeight G β h s / isingZ G β h * spinProd A s)
        = (∑ s : ConfigSpace V, spinProd A s * isingWeight G β h s) / isingZ G β h from by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun s _ => by ring)]
  rw [mul_comm (2 : ℝ), mul_div_assoc]
  rw [show (2 : ℝ) / (2 * isingZ G β h) = 1 / isingZ G β h from by
    rw [eq_div_iff (isingZ_ne_zero G β h)]
    field_simp
    rw [div_self (isingZ_ne_zero G β h)]]
  rw [mul_one_div]


theorem fgd_expectationJ_ghost_eq_odd (β h : ℝ) (A : Finset V) (hA : Odd A.card) :
    expectationJ (withGhost G) β (ghostCoupling h β (fun _ => 1))
        (insert none (A.map someEmb))
      = isingExpectation G β h (spinProd A) := by
  unfold expectationJ isingExpectation isingProb
  rw [fgd_partitionJ_ghost_eq]
  rw [fgd_num_ghost_eq_odd G β h A hA]
  rw [show (∑ s : ConfigSpace V, isingWeight G β h s / isingZ G β h * spinProd A s)
        = (∑ s : ConfigSpace V, spinProd A s * isingWeight G β h s) / isingZ G β h from by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun s _ => by ring)]
  rw [mul_comm (2 : ℝ), mul_div_assoc]
  rw [show (2 : ℝ) / (2 * isingZ G β h) = 1 / isingZ G β h from by
    rw [eq_div_iff (isingZ_ne_zero G β h)]
    field_simp
    rw [div_self (isingZ_ne_zero G β h)]]
  rw [mul_one_div]


theorem fgd_isingExpectation_eq_currentSum_ratio (β h : ℝ) (A : Finset V) (hA : Even A.card) :
    isingExpectation G β h (spinProd A)
      = currentSum (withGhost G) β (ghostCoupling h β (fun _ => 1)) (A.map someEmb)
          / currentSum (withGhost G) β (ghostCoupling h β (fun _ => 1)) ∅ := by
  rw [← fgd_expectationJ_ghost_eq G β h A hA, current_representation]


theorem fgd_isingExpectation_eq_currentSum_ratio_odd
    (β h : ℝ) (A : Finset V) (hA : Odd A.card) :
    isingExpectation G β h (spinProd A)
      = currentSum (withGhost G) β (ghostCoupling h β (fun _ => 1))
            (insert none (A.map someEmb))
          / currentSum (withGhost G) β (ghostCoupling h β (fun _ => 1)) ∅ := by
  rw [← fgd_expectationJ_ghost_eq_odd G β h A hA, current_representation]


theorem fgd_expectationJ_ghost_eq_nonvacuous :
    expectationJ (withGhost (⊤ : SimpleGraph (Fin 3))) 1
        (ghostCoupling 1 1 (fun _ => 1)) (({0, 1} : Finset (Fin 3)).map someEmb)
      = isingExpectation (⊤ : SimpleGraph (Fin 3)) 1 1 (spinProd ({0, 1} : Finset (Fin 3))) :=
  fgd_expectationJ_ghost_eq (⊤ : SimpleGraph (Fin 3)) 1 1 ({0, 1} : Finset (Fin 3)) (by decide)


theorem fgd_isingExpectation_eq_currentSum_ratio_nonvacuous :
    isingExpectation (⊤ : SimpleGraph (Fin 3)) 1 1 (spinProd ({0, 1} : Finset (Fin 3)))
      = currentSum (withGhost (⊤ : SimpleGraph (Fin 3))) 1 (ghostCoupling 1 1 (fun _ => 1))
            (({0, 1} : Finset (Fin 3)).map someEmb)
          / currentSum (withGhost (⊤ : SimpleGraph (Fin 3))) 1 (ghostCoupling 1 1 (fun _ => 1)) ∅ :=
  fgd_isingExpectation_eq_currentSum_ratio (⊤ : SimpleGraph (Fin 3)) 1 1
    ({0, 1} : Finset (Fin 3)) (by decide)


open StatMech.Sharpness.FluxEdgeCopy (sourcePairDisconnSum)

omit [Fintype V] in

theorem map_symmDiff' {W : Type*} [DecidableEq W] (A B : Finset V) (f : V ↪ W) :
    (A ∆ B).map f = (A.map f) ∆ (B.map f) := by
  ext z
  simp only [Finset.mem_map, Finset.mem_symmDiff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨hA, hB⟩ | ⟨hB, hA⟩
    · exact Or.inl ⟨⟨x, hA, rfl⟩, fun ⟨y, hy, hfy⟩ => hB (by rwa [f.injective hfy] at hy)⟩
    · exact Or.inr ⟨⟨x, hB, rfl⟩, fun ⟨y, hy, hfy⟩ => hA (by rwa [f.injective hfy] at hy)⟩
  · rintro (⟨⟨x, hA, rfl⟩, hB⟩ | ⟨⟨x, hB, rfl⟩, hA⟩)
    · exact ⟨x, Or.inl ⟨hA, fun hxB => hB ⟨x, hxB, rfl⟩⟩, rfl⟩
    · exact ⟨x, Or.inr ⟨hB, fun hxA => hA ⟨x, hxA, rfl⟩⟩, rfl⟩


theorem fgd_ghostCurrentRep_unconditional (β h : ℝ) (A : Finset V) {u v : V} (huv : u ≠ v)
    (hA : Even A.card) (hAuv : Even ((A ∆ {u, v}).card)) (huvcard : Even (({u, v} : Finset V).card))
    (hZne : currentSum (withGhost G) β (ghostCoupling h β (fun _ => 1)) ∅ ≠ 0) :
    (currentSum (withGhost G) β (ghostCoupling h β (fun _ => 1)) ∅) ^ 2
        * (isingExpectation G β h (spinProd A)
            - isingExpectation G β h (spinProd (A ∆ {u, v}))
              * isingExpectation G β h (spinProd {u, v}))
      = sourcePairDisconnSum (withGhost G) β (ghostCoupling h β (fun _ => 1))
          (A.map someEmb) ∅ (some u) (some v) := by
  
  have hsuv : (some u : Option V) ≠ some v := fun hc => huv (Option.some_injective V hc)
  
  have hrep₃ := fgd_isingExpectation_eq_currentSum_ratio G β h A hA
  have hrep₁ := fgd_isingExpectation_eq_currentSum_ratio G β h (A ∆ {u, v}) hAuv
  have hrep₂ := fgd_isingExpectation_eq_currentSum_ratio G β h ({u, v} : Finset V) huvcard
  
  have hmapdiff :
      (A ∆ {u, v}).map someEmb = (A.map someEmb) ∆ ({some u, some v} : Finset (Option V)) := by
    rw [map_symmDiff']
    congr 1
    ext z; simp [someEmb]
  have hmappair : ({u, v} : Finset V).map someEmb = ({some u, some v} : Finset (Option V)) := by
    ext z; simp [someEmb]
  rw [hmapdiff] at hrep₁
  rw [hmappair] at hrep₂
  
  exact GhostCurrentRep.gcr_ghostCurrentRep (withGhost G) β
    (ghostCoupling h β (fun _ => 1)) (A.map someEmb) hsuv
    (currentSum (withGhost G) β (ghostCoupling h β (fun _ => 1)) ∅)
    (isingExpectation G β h (spinProd A))
    (isingExpectation G β h (spinProd (A ∆ {u, v})))
    (isingExpectation G β h (spinProd {u, v}))
    rfl hZne hrep₃ hrep₁ hrep₂

end FieldGhostDict
end Sharpness
end StatMech
