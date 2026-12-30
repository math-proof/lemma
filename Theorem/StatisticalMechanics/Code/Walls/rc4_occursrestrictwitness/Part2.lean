module
import all Def.StatisticalMechanics.Code.Walls.rc4_occursrestrictwitness.Part2
public import Theorem.StatisticalMechanics.Code.Walls.rc3_core.Part3
public import Theorem.StatisticalMechanics.Code.Inequalities.PerOrbitCardClose.Part8
public import Theorem.StatisticalMechanics.Code.Walls.rc2_slabimgeqinter.Part3
public import Def.StatisticalMechanics.Code.Walls.rc4_occursrestrictwitness.Part2
open Finset
open scoped StatMech


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/rc4_occursrestrictwitness.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech ConfigSpace

variable {α : Type*}


@[simp] theorem pocRestrict_apply (k : ConfigSpace α × ConfigSpace α) (ω : ConfigSpace α)
    (s : DifferSub k) : pocRestrict k ω s = ω s.1 := by rfl


end StatMech.Walls
