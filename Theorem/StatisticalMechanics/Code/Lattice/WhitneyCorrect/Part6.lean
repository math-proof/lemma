module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Lattice.HypercubicLattice.Part5
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarDual.Part10
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarFaceGeometric.Part5
public import Theorem.StatisticalMechanics.Code.Lattice.CrossingParity.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.JordanEnclosure.Part6
public import Theorem.StatisticalMechanics.Code.Lattice.WhitneyBridge.Part3
public import Theorem.StatisticalMechanics.Code.Lattice.JordanBridgeCycle.Part10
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

theorem whc_site_eq_iff (x : Site 2) (c d : ℤ) : x = ![c, d] ↔ x 0 = c ∧ x 1 = d := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp_all

theorem whc_shared_hstep (a0 a1 b1 : ℤ) :
    sharedPrimalEdge ![a0, a1] ![a0, b1] = s(![a0, max a1 b1], ![a0 + 1, max a1 b1]) := by
  unfold sharedPrimalEdge; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]

theorem whc_shared_vstep (a0 b0 a1 : ℤ) (h : a0 ≠ b0) :
    sharedPrimalEdge ![a0, a1] ![b0, a1] = s(![max a0 b0, a1], ![max a0 b0, a1 + 1]) := by
  unfold sharedPrimalEdge
  rw [ite_eq_right (by simp only [Matrix.cons_val_zero]; exact h)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem whc_inv_bottom (a b : Site 2) (hab : (hypercubicLattice 2).Adj a b) :
    sharedPrimalEdge a b = s(![(0:ℤ), 0], ![1, 0]) ↔ s(a, b) = s(![(0:ℤ), 0], ![(0:ℤ), -1]) := by
  have ha : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hb : b = ![b 0, b 1] := by funext i; fin_cases i <;> rfl
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hab
  by_cases h0 : a 0 = b 0
  · rw [ha, hb, h0, whc_shared_hstep, Sym2.eq_iff, Sym2.eq_iff]
    simp only [whc_site_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · have h1 : a 1 = b 1 := by omega
    rw [ha, hb, h1, whc_shared_vstep (a 0) (b 0) (b 1) h0, Sym2.eq_iff, Sym2.eq_iff]
    simp only [whc_site_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; omega


theorem whc_inv_right (a b : Site 2) (hab : (hypercubicLattice 2).Adj a b) :
    sharedPrimalEdge a b = s(![(1:ℤ), 0], ![1, 1]) ↔ s(a, b) = s(![(0:ℤ), 0], ![(1:ℤ), 0]) := by
  have ha : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hb : b = ![b 0, b 1] := by funext i; fin_cases i <;> rfl
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hab
  by_cases h0 : a 0 = b 0
  · rw [ha, hb, h0, whc_shared_hstep, Sym2.eq_iff, Sym2.eq_iff]
    simp only [whc_site_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · have h1 : a 1 = b 1 := by omega
    rw [ha, hb, h1, whc_shared_vstep (a 0) (b 0) (b 1) h0, Sym2.eq_iff, Sym2.eq_iff]
    simp only [whc_site_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; omega


theorem whc_inv_top (a b : Site 2) (hab : (hypercubicLattice 2).Adj a b) :
    sharedPrimalEdge a b = s(![(1:ℤ), 1], ![0, 1]) ↔ s(a, b) = s(![(0:ℤ), 0], ![(0:ℤ), 1]) := by
  have ha : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hb : b = ![b 0, b 1] := by funext i; fin_cases i <;> rfl
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hab
  by_cases h0 : a 0 = b 0
  · rw [ha, hb, h0, whc_shared_hstep, Sym2.eq_iff, Sym2.eq_iff]
    simp only [whc_site_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · have h1 : a 1 = b 1 := by omega
    rw [ha, hb, h1, whc_shared_vstep (a 0) (b 0) (b 1) h0, Sym2.eq_iff, Sym2.eq_iff]
    simp only [whc_site_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; omega


theorem whc_inv_left (a b : Site 2) (hab : (hypercubicLattice 2).Adj a b) :
    sharedPrimalEdge a b = s(![(0:ℤ), 1], ![0, 0]) ↔ s(a, b) = s(![(0:ℤ), 0], ![(-1:ℤ), 0]) := by
  have ha : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hb : b = ![b 0, b 1] := by funext i; fin_cases i <;> rfl
  rw [hypercubicLattice_adj, Fin.sum_univ_two] at hab
  by_cases h0 : a 0 = b 0
  · rw [ha, hb, h0, whc_shared_hstep, Sym2.eq_iff, Sym2.eq_iff]
    simp only [whc_site_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · have h1 : a 1 = b 1 := by omega
    rw [ha, hb, h1, whc_shared_vstep (a 0) (b 0) (b 1) h0, Sym2.eq_iff, Sym2.eq_iff]
    simp only [whc_site_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; omega


end Lattice
end StatMech
