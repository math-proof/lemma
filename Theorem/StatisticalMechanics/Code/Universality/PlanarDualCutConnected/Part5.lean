module
import all Def.StatisticalMechanics.Code.Universality.BoxCrossingDichotomy
import all Def.StatisticalMechanics.Code.Universality.DualCircuitToWalk
import all Def.StatisticalMechanics.Code.Universality.DualCutToPath.Part3
import all Def.StatisticalMechanics.Code.Universality.PlanarDualCutConnected
import all Def.StatisticalMechanics.Code.Universality.PlanarDualCutConnected.Part4
public import Mathlib
public import Theorem.StatisticalMechanics.Code.RSW.Defs.Part7
public import Theorem.StatisticalMechanics.Code.RSW.SelfDuality.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.CrossingParity.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarDual.Part10
public import Def.StatisticalMechanics.Code.Lattice.Clusters.Part7
public import Theorem.StatisticalMechanics.Code.Lattice.FaceRegion.Part3
public import Theorem.StatisticalMechanics.Code.Lattice.JordanContour.Part3
public import Theorem.StatisticalMechanics.Code.Universality.BoxCrossingDichotomy
public import Theorem.StatisticalMechanics.Code.Universality.DualCircuitToWalk.Part4
public import Theorem.StatisticalMechanics.Code.Universality.DualCutToPath.Part4
public import Def.StatisticalMechanics.Code.Universality.PlanarDualCutConnected.Part5
open Set SimpleGraph
open StatMech.Lattice
open StatMech.RSW.Box


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/PlanarDualCutConnected.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Universality

variable {ω : ConfigSpace (Sym2 (Site 2))} {n : ℤ}


theorem pdc_dualWalk_endpoints (ω : ConfigSpace (Sym2 (Site 2))) (n : ℤ)
    {a b : Site 2} (ha : a ∈ leftSide 0 n 0 n) (hb : b ∈ rightSide 0 n 0 n) :
    rot90Fun a ∈ bottomSide (-n) 0 0 n ∧ rot90Fun b ∈ topSide (-n) 0 0 n :=
  ⟨dcp_rot90_leftSide n ha, dcp_rot90_rightSide n hb⟩


theorem pdc_rot90Inv_bottomSide (n : ℤ) {p : Site 2} (hp : p ∈ bottomSide (-n) 0 0 n) :
    rot90Inv p ∈ leftSide 0 n 0 n := by
  obtain ⟨hbox, h0⟩ := hp
  rw [mem_rect] at hbox
  refine ⟨?_, ?_⟩
  · rw [mem_rect, rot90Inv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · rw [rot90Inv]; simp [h0]


theorem pdc_rot90Inv_topSide (n : ℤ) {q : Site 2} (hq : q ∈ topSide (-n) 0 0 n) :
    rot90Inv q ∈ rightSide 0 n 0 n := by
  obtain ⟨hbox, h0⟩ := hq
  rw [mem_rect] at hbox
  refine ⟨?_, ?_⟩
  · rw [mem_rect, rot90Inv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · rw [rot90Inv]; simp [h0]


theorem pdc_primalConnects_of_DualCutConnectsRot (ω : ConfigSpace (Sym2 (Site 2))) (n : ℤ)
    (h : dcp_DualCutConnectsRot ω n) : pdc_PrimalBarrierConnects ω n := by
  obtain ⟨p₀, hp₀, q₀, hq₀, hreach⟩ := h
  refine ⟨rot90Inv p₀, pdc_rot90Inv_bottomSide n hp₀,
    rot90Inv q₀, pdc_rot90Inv_topSide n hq₀, ?_⟩
  exact pdc_primalReach_of_dualReach ω n hreach


theorem pdc_primalConnects_iff_DualCutConnectsRot (ω : ConfigSpace (Sym2 (Site 2))) (n : ℤ) :
    pdc_PrimalBarrierConnects ω n ↔ dcp_DualCutConnectsRot ω n :=
  ⟨pdc_DualCutConnectsRot_of_primalConnects ω n,
    pdc_primalConnects_of_DualCutConnectsRot ω n⟩


theorem pdc_share_at_inside (ω : ConfigSpace (Sym2 (Site 2))) (n : ℤ) {v w₁ w₂ : Site 2}
    (hbar₁ : dcw_isBarrierEdge ω n v w₁) (hbar₂ : dcw_isBarrierEdge ω n v w₂) :
    (pdc_barrierGraphPrimal ω n).Reachable w₁ w₂ := by
  have h1 : (pdc_barrierGraphPrimal ω n).Adj w₁ v := ⟨v, w₁, hbar₁, Or.inr ⟨rfl, rfl⟩⟩
  have h2 : (pdc_barrierGraphPrimal ω n).Adj v w₂ := ⟨v, w₂, hbar₂, Or.inl ⟨rfl, rfl⟩⟩
  exact h1.reachable.trans h2.reachable


theorem pdc_share_at_outside (ω : ConfigSpace (Sym2 (Site 2))) (n : ℤ) {v₁ v₂ w : Site 2}
    (hbar₁ : dcw_isBarrierEdge ω n v₁ w) (hbar₂ : dcw_isBarrierEdge ω n v₂ w) :
    (pdc_barrierGraphPrimal ω n).Reachable v₁ v₂ := by
  have h1 : (pdc_barrierGraphPrimal ω n).Adj v₁ w := ⟨v₁, w, hbar₁, Or.inl ⟨rfl, rfl⟩⟩
  have h2 : (pdc_barrierGraphPrimal ω n).Adj w v₂ := ⟨v₂, w, hbar₂, Or.inr ⟨rfl, rfl⟩⟩
  exact h1.reachable.trans h2.reachable


theorem pdc_barrierEdge_reachable (ω : ConfigSpace (Sym2 (Site 2))) (n : ℤ) {v w : Site 2}
    (hbar : dcw_isBarrierEdge ω n v w) :
    (pdc_barrierGraphPrimal ω n).Reachable v w :=
  (show (pdc_barrierGraphPrimal ω n).Adj v w from ⟨v, w, hbar, Or.inl ⟨rfl, rfl⟩⟩).reachable


theorem pdc_allClosed_leftReach_x0 (n : ℤ) {v : Site 2}
    (hv : v ∈ bcd_leftReach (fun _ => false) n) : v 0 = 0 := by
  obtain ⟨_hvbox, x, hxL, hvbox', hconn⟩ := hv
  have hxv : (⟨x, leftSide_subset hxL⟩ : (rect 0 n 0 n)) = ⟨v, hvbox'⟩ := by
    obtain ⟨w⟩ := hconn
    cases w with
    | nil => rfl
    | cons hadj _ =>
        exfalso
        rw [openSubgraphInduce_adj, openSubgraph_adj] at hadj; simp at hadj
  have hxveq : x = v := by have := congrArg Subtype.val hxv; simpa using this
  rw [← hxveq]; exact hxL.2


theorem pdc_allClosed_noH (n : ℤ) (hn : 1 ≤ n) :
    ¬ HorizontalCrossing (fun _ => false) 0 n 0 n := by
  rw [bcd_no_horizontal_iff_right_unreachable]
  intro y hy hyL
  have h0 := pdc_allClosed_leftReach_x0 n hyL
  have hyn : y 0 = n := hy.2
  omega


theorem pdc_allClosed_rightSide_isolated (n : ℤ) (hn : 2 ≤ n) {b : Site 2}
    (hb : b ∈ rightSide 0 n 0 n) (z : Site 2) :
    ¬ (pdc_barrierGraphPrimal (fun _ => false) n).Adj b z := by
  have hbn : b 0 = n := hb.2
  rintro ⟨v, w, hvw, (⟨ha, _⟩ | ⟨ha, _⟩)⟩
  · subst ha; have := pdc_allClosed_leftReach_x0 n hvw.1; omega
  · subst ha
    have hz0 : v 0 = 0 := pdc_allClosed_leftReach_x0 n hvw.1
    have hadj := hvw.2.2.2
    rw [hypercubicLattice_adj, Fin.sum_univ_two] at hadj
    have h1 : (v 0 - b 0).natAbs = n.natAbs := by rw [hz0, hbn]; simp
    omega


theorem pdc_allClosed_not_primalConnects (n : ℤ) (hn : 2 ≤ n) :
    ¬ pdc_PrimalBarrierConnects (fun _ => false) n := by
  rintro ⟨a, ha, b, hb, hreach⟩
  have hab : a = b := by
    obtain ⟨w⟩ := hreach.symm
    cases w with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (pdc_allClosed_rightSide_isolated n hn hb _)
  subst hab
  have h0 : a 0 = 0 := ha.2
  have hn' : a 0 = n := hb.2
  omega


theorem pdc_allClosed_not_DualCutConnectsRot (n : ℤ) (hn : 2 ≤ n) :
    ¬ dcp_DualCutConnectsRot (fun _ => false) n := by
  intro h
  exact pdc_allClosed_not_primalConnects n hn
    (pdc_primalConnects_of_DualCutConnectsRot (fun _ => false) n h)

end Universality
end StatMech
