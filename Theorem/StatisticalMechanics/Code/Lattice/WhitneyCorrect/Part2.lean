module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Lattice.HypercubicLattice.Part5
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarDual.Part10
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarFaceGeometric.Part5
public import Theorem.StatisticalMechanics.Code.Lattice.CrossingParity.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.JordanEnclosure.Part6
public import Theorem.StatisticalMechanics.Code.Lattice.WhitneyBridge.Part3
public import Theorem.StatisticalMechanics.Code.Lattice.JordanBridgeCycle.Part10
public import Def.StatisticalMechanics.Code.Lattice.WhitneyCorrect
open SimpleGraph Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Lattice/WhitneyCorrect.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Lattice

@[simp] theorem whc_dualCross_nil (H : SimpleGraph (Site 2)) (x : Site 2) :
    whc_dualCross H (SimpleGraph.Walk.nil : (hypercubicLattice 2).Walk x x) = 0 := by
  classical
  simp [whc_dualCross]

open Classical in

theorem whc_dualCross_cons (H : SimpleGraph (Site 2)) {a b c : Site 2}
    (hab : (hypercubicLattice 2).Adj a b) (p : (hypercubicLattice 2).Walk b c) :
    whc_dualCross H (Walk.cons hab p) =
      (if whc_isCross H a b then 1 else 0) + whc_dualCross H p := by
  rw [whc_dualCross, whc_dualCross, SimpleGraph.Walk.edges_cons, List.countP_cons]
  have hsymm : ∀ x y : Site 2,
      (sharedPrimalEdge x y ∈ H.edgeSet ∨ sharedPrimalEdge y x ∈ H.edgeSet) =
        (sharedPrimalEdge y x ∈ H.edgeSet ∨ sharedPrimalEdge x y ∈ H.edgeSet) := by
    intro x y
    simp only [eq_iff_iff]
    tauto
  if h : whc_isCross H a b then
    have hdec : decide (Sym2.lift
        ⟨fun x y => sharedPrimalEdge x y ∈ H.edgeSet ∨
          sharedPrimalEdge y x ∈ H.edgeSet, hsymm⟩ s(a, b)) = true := by
      change decide (whc_isCross H a b) = true
      exact decide_eq_true h
    rw [ite_eq_left hdec, ite_eq_left h]
    ring
  else
    have hdec : ¬ decide (Sym2.lift
        ⟨fun x y => sharedPrimalEdge x y ∈ H.edgeSet ∨
          sharedPrimalEdge y x ∈ H.edgeSet, hsymm⟩ s(a, b)) = true := by
      change ¬ decide (whc_isCross H a b) = true
      simp [h]
    rw [ite_eq_right hdec, ite_eq_right h]
    ring


end Lattice
end StatMech
