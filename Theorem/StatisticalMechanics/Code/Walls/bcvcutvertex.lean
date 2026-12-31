module
import all Def.StatisticalMechanics.Code.Walls.bkgclassicalforest
import all Def.StatisticalMechanics.Code.Walls.bgnglobalcontract.Part4
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.bc71spanningtree.Part2
public import Theorem.StatisticalMechanics.Code.Walls.bgnglobalcontract.Part4
open Set SimpleGraph Finset MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal
open StatMech StatMech.Lattice StatMech.ConfigSpace
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bcvcutvertex.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech.Percolation


theorem bcv_neighbor_of_walk {V : Type*} {K : SimpleGraph V} {x : V} :
    ∀ {a : V}, K.Walk a x → a ≠ x →
      ∃ w, K.Adj w x ∧ (bkg_deleteVertex K x).Reachable a w
  | _, SimpleGraph.Walk.nil, hax => absurd rfl hax
  | a, SimpleGraph.Walk.cons (v := b) h q, hax => by
      by_cases hbx : b = x
      · subst hbx
        exact ⟨a, h, SimpleGraph.Reachable.refl a⟩
      · obtain ⟨w, hwadj, hwreach⟩ := bcv_neighbor_of_walk q hbx
        have hstep : (bkg_deleteVertex K x).Adj a b := ⟨h, hax, hbx⟩
        exact ⟨w, hwadj, hstep.reachable.trans hwreach⟩


theorem bcv_deleteVertex_mono {V : Type*} {T H : SimpleGraph V} (hTH : T ≤ H) (x : V) :
    bkg_deleteVertex T x ≤ bkg_deleteVertex H x := by
  intro a b hab
  exact ⟨hTH hab.1, hab.2.1, hab.2.2⟩


theorem bcv_degree_ge_components {V : Type*} [Fintype V] {H T : SimpleGraph V} [DecidableRel T.Adj]
    (hTH : T ≤ H) (hTconn : T.Connected) (x : V) {k : ℕ} (a : Fin k → V)
    (hne : ∀ i, a i ≠ x)
    (hsep : ∀ i j, i ≠ j → ¬ (bkg_deleteVertex H x).Reachable (a i) (a j)) :
    k ≤ T.degree x := by
  classical
  
  have harm : ∀ i, ∃ w, T.Adj w x ∧ (bkg_deleteVertex T x).Reachable (a i) w := by
    intro i
    obtain ⟨p⟩ := hTconn.preconnected (a i) x
    exact bcv_neighbor_of_walk p (hne i)
  choose w hwadj hwreach using harm
  
  have hmem : ∀ i, w i ∈ T.neighborFinset x := by
    intro i; rw [SimpleGraph.mem_neighborFinset]; exact (hwadj i).symm
  
  have hinj : Function.Injective w := by
    intro i j hij
    by_contra hne'
    
    have hreach_T : (bkg_deleteVertex T x).Reachable (a i) (a j) :=
      (hwreach i).trans (hij ▸ (hwreach j).symm)
    
    have hreach_H : (bkg_deleteVertex H x).Reachable (a i) (a j) :=
      hreach_T.mono (bcv_deleteVertex_mono hTH x)
    exact hsep i j hne' hreach_H
  
  calc k = (Finset.univ : Finset (Fin k)).card := by rw [Finset.card_univ, Fintype.card_fin]
    _ ≤ (T.neighborFinset x).card :=
        Finset.card_le_card_of_injOn w (fun i _ => hmem i) (fun i _ j _ h => hinj h)
    _ = T.degree x := SimpleGraph.card_neighborFinset_eq_degree T x


theorem bcv_spanningTree_degree_ge {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hH : H.Connected) (x : V) {k : ℕ} (a : Fin k → V)
    (hne : ∀ i, a i ≠ x)
    (hsep : ∀ i j, i ≠ j → ¬ (bkg_deleteVertex H x).Reachable (a i) (a j)) :
    ∃ T : SimpleGraph V, T ≤ H ∧ T.IsTree ∧ (∀ (_ : DecidableRel T.Adj), k ≤ T.degree x) := by
  classical
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  refine ⟨T, hTH, hT, fun _ => ?_⟩
  exact bcv_degree_ge_components hTH hT.connected x a hne hsep


theorem bcv_sep3 {V : Type*} {K : SimpleGraph V} {b : Fin 3 → V}
    (h01 : ¬ K.Reachable (b 0) (b 1)) (h02 : ¬ K.Reachable (b 0) (b 2))
    (h12 : ¬ K.Reachable (b 1) (b 2)) :
    ∀ i j, i ≠ j → ¬ K.Reachable (b i) (b j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact h01 | exact h02 | exact h12
      | exact fun h => h01 h.symm | exact fun h => h02 h.symm | exact fun h => h12 h.symm


theorem bcv_trif_degree_ge_three {V : Type*} [Fintype V] {H T : SimpleGraph V} [DecidableRel T.Adj]
    (hTH : T ≤ H) (hTconn : T.Connected) {x a₁ a₂ a₃ : V}
    (hne₁ : a₁ ≠ x) (hne₂ : a₂ ≠ x) (hne₃ : a₃ ≠ x)
    (hsep₁₂ : ¬ (bkg_deleteVertex H x).Reachable a₁ a₂)
    (hsep₁₃ : ¬ (bkg_deleteVertex H x).Reachable a₁ a₃)
    (hsep₂₃ : ¬ (bkg_deleteVertex H x).Reachable a₂ a₃) :
    3 ≤ T.degree x := by
  have h := bcv_degree_ge_components hTH hTconn x (![a₁, a₂, a₃] : Fin 3 → V)
    (by intro i; fin_cases i <;> assumption)
    (bcv_sep3 (b := ![a₁, a₂, a₃]) hsep₁₂ hsep₁₃ hsep₂₃)
  simpa using h


theorem bcv_bgnW_test {T : SimpleGraph (Fin 8)} [DecidableRel T.Adj]
    (hTH : T ≤ bgn_W) (hTconn : T.Connected) :
    3 ≤ T.degree 0 ∧ 3 ≤ T.degree 1 := by
  obtain ⟨⟨_, _, _, h23, h26, h36⟩, ⟨_, _, _, h45, h46, h56⟩, _, _, _⟩ := bgn_crossing_witness
  refine ⟨?_, ?_⟩
  · exact bcv_trif_degree_ge_three hTH hTconn
      (by decide) (by decide) (by decide) h23 h26 h36
  · exact bcv_trif_degree_ge_three hTH hTconn
      (by decide) (by decide) (by decide) h45 h46 h56


theorem bcv_bgnW_connected : bgn_W.Connected := by decide


theorem bcv_bgnW_spanningTree_deg3 :
    ∃ T : SimpleGraph (Fin 8), T ≤ bgn_W ∧ T.IsTree ∧
      (∀ (_ : DecidableRel T.Adj), 3 ≤ T.degree 0 ∧ 3 ≤ T.degree 1) := by
  classical
  obtain ⟨T, hTH, hT⟩ := bcv_bgnW_connected.exists_isTree_le
  exact ⟨T, hTH, hT, fun _ => bcv_bgnW_test hTH hT.connected⟩


end StatMech.Walls
