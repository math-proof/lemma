module
import all Def.StatisticalMechanics.Code.Walls.gc25resummation.Part2
import all Def.StatisticalMechanics.Code.Walls.gc81grahamthreereplica
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.gc25resummation.Part2
public import Theorem.StatisticalMechanics.Code.Walls.gc37hdom.Part4
public import Theorem.StatisticalMechanics.Code.Walls.gc80bookroute
public import Theorem.StatisticalMechanics.Code.Walls.FaithfulnessAudit.Part2
public import Def.StatisticalMechanics.Code.Walls.gc81grahamthreereplica
open Finset BigOperators SimpleGraph
open scoped symmDiff
open Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.openClassical false
set_option linter.style.setOption false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 1600000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/gc81grahamthreereplica.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech StatMech.Ising StatMech.Sharpness

open StatMech.Sharpness.RandomCurrent StatMech.Sharpness.FluxEdgeCopy

open StatMech.Sharpness.FieldGhostDict

open StatMech.Walls.Gc5EqGap StatMech.Walls.GhcEqGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]


theorem gc81_natRes_iff_residualZero (β h : ℝ) (o x y : V)
    (hox : o ≠ x) (hoy : o ≠ y) (hxy : x ≠ y) :
    gc25_NativeResummation G β h o x y ↔ gc81_natRes_residual G β h o x y = 0 := by
  unfold gc25_NativeResummation gc81_natRes_residual cs81
  rw [gc25_threeGap_sum_decomp G β h o x y hox hoy hxy]
  constructor
  · intro h1; linarith [h1]
  · intro h1; linarith [h1]


end StatMech.Walls
