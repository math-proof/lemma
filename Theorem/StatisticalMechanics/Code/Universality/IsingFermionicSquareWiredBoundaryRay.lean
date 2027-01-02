module
import all Def.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredBoundaryRay
public import Theorem.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredBoundaryPhase
public import Def.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredBoundaryRay


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/IsingFermionicSquareWiredBoundaryRay.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open Finset Complex SimpleGraph

open StatMech StatMech.FK StatMech.Lattice StatMech.FrontierD

noncomputable section

namespace FKIsingDobrushinDomain

variable {P : PlanarZ2Subgraph} {M : Type*} [Fintype M] [DecidableEq M]


theorem fermionicObservable_eq_signedExplorationMass_mul_phase
    (D : FKIsingDobrushinDomain P M) (e : M) (phase : Complex)
    (hphase : ∀ omega, e ∈ D.exploration omega →
      D.windingPhase omega e ^ 2 = phase ^ 2) :
    D.fermionicObservable e =
      (D.signedExplorationMass e phase : Complex) * phase := by
  unfold fermionicObservable signedExplorationMass
  rw [Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro omega homega
  by_cases he : e ∈ D.exploration omega
  · by_cases hp : D.windingPhase omega e = phase
    · simp [fermionicSummand, he, hp]
    · have hneg : D.windingPhase omega e = -phase :=
        (sq_eq_sq_iff_eq_or_eq_neg.mp (hphase omega he)).resolve_left hp
      have hnpeq : -phase ≠ phase := fun h ↦ hp (hneg.trans h)
      simp [fermionicSummand, he, hneg, hnpeq]
  · simp [fermionicSummand, he]


theorem exists_nonnegative_boundary_square_of_phase_sq
    (D : FKIsingDobrushinDomain P M)
    (e : M) (normal phase : Complex) (r : Real)
    (hphase : ∀ omega, e ∈ D.exploration omega →
      D.windingPhase omega e ^ 2 = phase ^ 2)
    (hr : 0 ≤ r) (hline : normal * phase ^ 2 = (r : Complex)) :
    ∃ t : Real, 0 ≤ t ∧
      normal * D.fermionicObservable e ^ 2 = (t : Complex) := by
  let mass := D.signedExplorationMass e phase
  refine ⟨mass ^ 2 * r, mul_nonneg (sq_nonneg mass) hr, ?_⟩
  rw [D.fermionicObservable_eq_signedExplorationMass_mul_phase
    e phase hphase]
  calc
    normal * ((mass : Complex) * phase) ^ 2 =
        (mass : Complex) ^ 2 * (normal * phase ^ 2) := by ring
    _ = (mass : Complex) ^ 2 * (r : Complex) := by rw [hline]
    _ = ((mass ^ 2 * r : Real) : Complex) := by push_cast; ring

end FKIsingDobrushinDomain


theorem fkIsingSquare_exp_turn_modEq_eight
    (a b : Int) (h : a ≡ b [ZMOD 8]) :
    Complex.exp (Complex.I *
        (((a : Real) * (Real.pi / 4) : Real) : Complex)) =
      Complex.exp (Complex.I *
        (((b : Real) * (Real.pi / 4) : Real) : Complex)) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨-k, ?_⟩
  have hkR := congrArg (fun z : Int ↦ (z : Real)) hk
  push_cast at hkR
  have hangR : (a : Real) * (Real.pi / 4) =
      (b : Real) * (Real.pi / 4) + (-k : Real) * (2 * Real.pi) := by
    linear_combination (Real.pi / 4) * (-hkR)
  have hangC := congrArg (fun z : Real ↦ (z : Complex)) hangR
  push_cast at hangC ⊢
  linear_combination Complex.I * hangC


end
end StatMech.Universality
