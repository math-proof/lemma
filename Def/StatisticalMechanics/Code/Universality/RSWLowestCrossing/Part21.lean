module
import all Def.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part11
import all Def.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part19
import all Def.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part20
public import Theorem.StatisticalMechanics.Code.Percolation.Exploration.Part5
public import Theorem.StatisticalMechanics.Code.Percolation.OffClusterIndep.Part4
public import Theorem.StatisticalMechanics.Code.Percolation.SurfaceReassembly
public import Theorem.StatisticalMechanics.Code.RSW.Defs.Part7
public import Theorem.StatisticalMechanics.Code.Inequalities.Harris
public import Theorem.StatisticalMechanics.Code.Lattice.JordanExteriorClosure.Part8
public import Theorem.StatisticalMechanics.Code.Lattice.ClosedContourSeparation.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.StraightWalk.Part4
public import Theorem.StatisticalMechanics.Code.Universality.CrossingTranslationInvariance.Part3
public import Theorem.StatisticalMechanics.Code.Universality.ConnectedRCoastClose.Part13
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Theorem.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part21
open Function MeasureTheory Set
open scoped ENNReal NNReal BigOperators


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/RSWLowestCrossing.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Universality

open StatMech.Percolation

open StatMech.Lattice

open StatMech.RSW.Box

variable {E : Type*}


noncomputable def rlc_rot180RightPath {n : ℤ}
    (gamma : RlcRightDiagonalPath n) : RlcLeftDiagonalPath n := by
  let x : leftSide (-2 * n) 0 (-n) n :=
    ⟨rlc_rot180 (gamma.1.2.1 : Site 2), by
      rw [mem_leftSide]
      have hy := gamma.1.2.1.2
      rw [mem_rightSide] at hy
      refine ⟨(rlc_rot180_mem_rightRect_iff_leftRect n _).mp hy.1, ?_⟩
      simpa using congrArg Neg.neg hy.2⟩
  let y : rightSide (-2 * n) 0 (-n) n :=
    ⟨rlc_rot180 (gamma.1.1 : Site 2), by
      rw [mem_rightSide]
      have hx := gamma.1.1.2
      rw [mem_leftSide] at hx
      refine ⟨(rlc_rot180_mem_rightRect_iff_leftRect n _).mp hx.1, ?_⟩
      simpa using congrArg Neg.neg hx.2⟩
  let w := gamma.1.2.2.1.reverse.map (rlc_rot180RightInducedHom n)
  have hw : w.IsPath := by
    exact gamma.1.2.2.1.reverse.map_isPath_of_injective
      (rlc_rot180RightInducedHom_injective n) gamma.1.2.2.2.reverse
  refine ⟨⟨x, y, ⟨w, hw⟩⟩, ?_, ?_⟩
  · change -(gamma.1.2.1 : Site 2) 1 ≤ 0
    exact neg_nonpos.mpr gamma.2.2
  · change 0 ≤ -(gamma.1.1 : Site 2) 1
    simpa [rlc_lowerHalf] using gamma.2.1

end Universality
end StatMech
