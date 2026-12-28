module
import all Abbrev.StatisticalMechanics.Code.FK.InfiniteVolume
import all Def.StatisticalMechanics.Code.FK.FKUniquenessClose
import all Def.StatisticalMechanics.Code.FK.PressureDiff
import all Def.StatisticalMechanics.Code.FK.SecantClose
import all Def.StatisticalMechanics.Code.FK.SecantClose.Part2
import all Def.StatisticalMechanics.Code.FK.SecantClose.Part3
import all Def.StatisticalMechanics.Code.FK.TwoPointInfinite.Part2
public import Mathlib
public import Theorem.StatisticalMechanics.Code.FK.PressureDiff
public import Theorem.StatisticalMechanics.Code.FK.TiltSecant.Part2
public import Theorem.StatisticalMechanics.Code.FK.FKUniquenessClose3
public import Def.StatisticalMechanics.Code.FK.SecantClose.Part3
open MeasureTheory Set Filter Topology Real
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/SecantClose.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

open ConfigSpace StatMech.Lattice


theorem fsc_softplus_hasDerivAt (t : ℝ) :
    HasDerivAt fsc_softplus (fsc_logistic t) t := by
  unfold fsc_softplus fsc_logistic
  have he : HasDerivAt (fun t => 1 + Real.exp t) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  have hpos : (1 : ℝ) + Real.exp t ≠ 0 := by positivity
  have := he.log hpos
  convert this using 1


theorem fsc_deriv_softplus : deriv fsc_softplus = fsc_logistic := by
  funext t; exact (fsc_softplus_hasDerivAt t).deriv


theorem fsc_softplus_differentiable : Differentiable ℝ fsc_softplus :=
  fun t => (fsc_softplus_hasDerivAt t).differentiableAt


theorem fsc_softplus_convexOn : ConvexOn ℝ univ fsc_softplus := by
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · exact fsc_softplus_differentiable.continuous.continuousOn
  · exact fsc_softplus_differentiable.differentiableOn
  · rw [fsc_deriv_softplus, interior_univ]
    exact fsc_logistic_strictMono.monotone.monotoneOn _


theorem fsc_softplus_pressureRightDeriv (t : ℝ) :
    pressureRightDeriv fsc_softplus t = fsc_logistic t := by
  unfold pressureRightDeriv
  rw [(fsc_softplus_hasDerivAt t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)]


theorem fsc_softplus_pressureLeftDeriv (t : ℝ) :
    pressureLeftDeriv fsc_softplus t = fsc_logistic t := by
  unfold pressureLeftDeriv
  rw [(fsc_softplus_hasDerivAt t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio t)]


theorem fsc_freeEnergyData_satisfiable :
    ∃ g : ℝ → ℝ, ConvexOn ℝ univ g
      ∧ (∀ t, fsc_logistic t = pressureRightDeriv g t)
      ∧ (∀ t, fsc_logistic t = pressureLeftDeriv g t) :=
  ⟨fsc_softplus, fsc_softplus_convexOn,
    fun t => (fsc_softplus_pressureRightDeriv t).symm,
    fun t => (fsc_softplus_pressureLeftDeriv t).symm⟩


theorem fk_uniqueness_q2_secant_from_freeEnergyData (d N : ℕ) (eb : Sym2 (boxVerts d N))
    (hdata : fsc_FreeEnergyData d N eb) :
    ∃ S : Set ℝ, S.Countable ∧
      ∀ p ∉ S, ∀ (hp : 0 < p) (hp1 : p < 1)
        (phi : Measure (ConfigSpace (Sym2 (Site d)))),
        ((freeInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2) : Measure _).real
            (boxRestrict d N ⁻¹' (boxEdgeOpenEvent d N eb)) ≤ phi.real
              (boxRestrict d N ⁻¹' (boxEdgeOpenEvent d N eb))
          ∧ phi.real (boxRestrict d N ⁻¹' (boxEdgeOpenEvent d N eb))
              ≤ (wiredInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2) : Measure _).real
                  (boxRestrict d N ⁻¹' (boxEdgeOpenEvent d N eb))) →
        phi.real (boxRestrict d N ⁻¹' (boxEdgeOpenEvent d N eb))
            = (freeInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2) : Measure _).real
                (boxRestrict d N ⁻¹' (boxEdgeOpenEvent d N eb))
          ∧ phi.real (boxRestrict d N ⁻¹' (boxEdgeOpenEvent d N eb))
              = (wiredInfiniteVolume d hp hp1 (by norm_num : (0:ℝ) < 2) : Measure _).real
                  (boxRestrict d N ⁻¹' (boxEdgeOpenEvent d N eb)) :=
  fk_uniqueness_off_countable_q2_full d N eb (fsc_secant d N eb hdata)

end FK
end StatMech
