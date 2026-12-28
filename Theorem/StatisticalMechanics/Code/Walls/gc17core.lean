module
import all Def.StatisticalMechanics.Code.Ising.AizenmanBarsky.Part2
import all Def.StatisticalMechanics.Code.Sharpness.FieldGhostDict.Part2
import all Def.StatisticalMechanics.Code.Sharpness.RandomCurrent.Part8
import all Def.StatisticalMechanics.Code.Walls.gc10ghostfourpoint
import all Def.StatisticalMechanics.Code.Walls.gc15core.Part2
import all Def.StatisticalMechanics.Code.Walls.gc15core.Part3
import all Def.StatisticalMechanics.Code.Walls.ghc_urselleqgap
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.gc16core.Part4
public import Theorem.StatisticalMechanics.Code.Walls.gc10ghostfourpoint
public import Theorem.StatisticalMechanics.Code.Ising.EnsembleGHS
public import Theorem.StatisticalMechanics.Code.Ising.AizenmanBarsky.Part5
open Finset BigOperators SimpleGraph
open scoped symmDiff
open Classical
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.style.openClassical false
set_option maxHeartbeats 1600000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/gc17core.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech StatMech.Ising StatMech.Sharpness

open StatMech.Sharpness.FieldGhostDict

open StatMech.Walls.Gc5EqGap StatMech.Walls.GhcEqGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]


theorem gc17_tsum_threeGap_eq_u3 (β h : ℝ) (o x y : V)
    (hox : o ≠ x) (hoy : o ≠ y) (hxy : x ≠ y) :
    ∑' m, gc15_threeGap G β h o x y m = (gc15_Z0 G β h) ^ 3 * eg_ursell3 G β h o x y :=
  (gc15_u3_eq_tsum_threeGap G β h o x y hox hoy hxy).symm


theorem gc17_tsum_threeGap_summable (β h : ℝ) (o x y : V) :
    Summable (gc15_threeGap G β h o x y) := by
  set J' := ghostCoupling h β (fun _ : Sym2 V => (1 : ℝ))
  have s0 := gc15_summable_tFiber (withGhost G) β J' ∅ ∅
    ({some o, some x, some y, none} : Finset (Option V))
  have s1 := gc15_summable_tFiber (withGhost G) β J' ∅ {some o, none} {some x, some y}
  have s2 := gc15_summable_tFiber (withGhost G) β J' ∅ {some o, some x} {some y, none}
  have s3 := gc15_summable_tFiber (withGhost G) β J' ∅ {some o, some y} {some x, none}
  have s4 := gc15_summable_tFiber (withGhost G) β J' {some o, none} {some x, none} {some y, none}
  exact (((s0.sub s1).sub s2).sub s3).add (s4.mul_left 2)


theorem gc17_u3_eq_U4_plus_triple (β h : ℝ) (o x y : V)
    (hox : o ≠ x) (hoy : o ≠ y) (hxy : x ≠ y) :
    eg_ursell3 G β h o x y
      = eg_ursell4_ghostPlus G β h o x y
        + 2 * (onePt G β h o * onePt G β h x * onePt G β h y) :=
  gc10_ghostFourPoint G β h o x y hox hoy hxy


theorem gc17_triple_nonneg (β h : ℝ) (hβ : 0 ≤ β) (hh : 0 ≤ h) (o x y : V) :
    0 ≤ onePt G β h o * onePt G β h x * onePt G β h y :=
  mul_nonneg (mul_nonneg (expectation_spin_nonneg G β h hβ hh o)
    (expectation_spin_nonneg G β h hβ hh x)) (expectation_spin_nonneg G β h hβ hh y)


theorem gc17_u3_le_triple_of_lebowitz (β h : ℝ) (o x y : V)
    (hox : o ≠ x) (hoy : o ≠ y) (hxy : x ≠ y)
    (hU4 : eg_ursell4_ghostPlus G β h o x y ≤ 0) :
    eg_ursell3 G β h o x y ≤ 2 * (onePt G β h o * onePt G β h x * onePt G β h y) := by
  rw [gc17_u3_eq_U4_plus_triple G β h o x y hox hoy hxy]
  linarith


end StatMech.Walls
