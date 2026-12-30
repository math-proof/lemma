module
import all Def.StatisticalMechanics.Code.Lattice.HypercubicLattice.Part2
import all Def.StatisticalMechanics.Code.Lattice.JordanEnclosure.Part2
import all Def.StatisticalMechanics.Code.RSW.Defs
import all Def.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part25
import all Def.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part26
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
public import Def.StatisticalMechanics.Code.Universality.RSWLowestCrossing.Part26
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


theorem rlc_swappedBelowSet_spec {n : ℤ} (hn : 0 < n)
    (gamma : RlcRightDiagonalPath n) :
    (∀ z : Site 2, z ∈ rect (-n) n 0 (2 * n) → z 0 = -n →
      z ∈ rlc_swappedBelowSet hn gamma) ∧
    (∀ z : Site 2, z ∈ rect (-n) n 0 (2 * n) → z 0 = n →
      z ∉ rlc_swappedBelowSet hn gamma) ∧
    (∀ u v : Site 2, u ∈ rect (-n) n 0 (2 * n) →
      v ∈ rect (-n) n 0 (2 * n) →
      (hypercubicLattice 2).Adj u v →
      bdEdge (rlc_swappedBelowSet hn gamma) s(u, v) →
      u ∈ rlc_swappedRightPathSupport gamma ∨
        v ∈ rlc_swappedRightPathSupport gamma) :=
  Classical.choose_spec (rlc_rightPath_arcSeparatingSet hn gamma)


end Universality
end StatMech
