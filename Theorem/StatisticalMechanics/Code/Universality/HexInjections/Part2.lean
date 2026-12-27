module
import all Def.StatisticalMechanics.Code.Universality.HexBridge
import all Def.StatisticalMechanics.Code.Universality.HexInjections.Part2
import all Def.StatisticalMechanics.Code.Universality.HexLattice.Part9
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Universality.HexLattice.Part11
public import Theorem.StatisticalMechanics.Code.Universality.HexConnEndgame
public import Theorem.StatisticalMechanics.Code.Universality.HexBridge.Part6
public import Def.StatisticalMechanics.Code.Universality.HexInjections.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexInjections.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open Complex

open scoped BigOperators


theorem hexColumnOfWidth_colSum (a : ℂ) (h0 : ℤ) (T : ℕ) (χ : ℝ)
    (mem : List ℤ → Prop) (hreach hsummable hle_one) (y : ℝ) :
    (hexColumnOfWidth a h0 T χ mem hreach hsummable hle_one).colSum y
      = ∑' w : {ts // mem ts}, y ^ (HexWalk.ofTurns a h0 w.1).numVertices := by unfold hexColumnOfWidth; rfl


end StatMech.Universality
