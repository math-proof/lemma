module
import all Def.StatisticalMechanics.Code.Walls.gh4eq22
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Walls.gc85bthreereplicaswitch.Part3
public import Theorem.StatisticalMechanics.Code.Walls.gh3weightedcor3.Part2
public import Def.StatisticalMechanics.Code.Walls.gh4eq22
open Finset BigOperators SimpleGraph
open scoped symmDiff
open Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.openClassical false
set_option linter.style.setOption false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option maxHeartbeats 1600000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/gh4eq22.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech StatMech.Ising StatMech.Sharpness

open StatMech.Sharpness.RandomCurrent

open StatMech.Walls.GhcEqGap

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

variable {W : Type*} [DecidableEq W] [Fintype W]


@[simp] lemma gh4_mem_bondCompOf {ends : ι → Sym2 W} {K : Finset ι} {u : W} {i : ι} :
    i ∈ gh4_bondCompOf ends K u ↔ i ∈ K ∧ ∃ x ∈ ends i, connK ends K u x := by
  simp [gh4_bondCompOf]


lemma gh4_bondCompOf_subset (ends : ι → Sym2 W) (K : Finset ι) (u : W) :
    gh4_bondCompOf ends K u ⊆ K := Finset.filter_subset _ _


end StatMech.Walls
