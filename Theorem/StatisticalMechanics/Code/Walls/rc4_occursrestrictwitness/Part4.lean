module
import all Def.StatisticalMechanics.Code.Walls.rc4_occursrestrictwitness.Part3
import all Def.StatisticalMechanics.Code.Walls.rc4_occursrestrictwitness.Part4
public import Theorem.StatisticalMechanics.Code.Walls.rc3_core.Part3
public import Theorem.StatisticalMechanics.Code.Inequalities.PerOrbitCardClose.Part8
public import Theorem.StatisticalMechanics.Code.Walls.rc2_slabimgeqinter.Part3
public import Def.StatisticalMechanics.Code.Walls.rc4_occursrestrictwitness.Part4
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


@[simp] theorem mem_pocFrozenRestrict (k : ConfigSpace α × ConfigSpace α)
    (A : Set (ConfigSpace α)) (σ : ConfigSpace (DifferSub k)) :
    σ ∈ pocFrozenRestrict k A ↔ pocUnrestrict k σ ∈ A := Iff.rfl


end StatMech.Walls
