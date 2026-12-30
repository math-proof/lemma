module
import all Def.StatisticalMechanics.Code.Walls.rc5_reflectinvolution.Part2
import all Def.StatisticalMechanics.Code.Walls.rmr_reflectinvolution.Part2
public import Theorem.StatisticalMechanics.Code.Walls.rmr_reflectinvolution.Part2
public import Theorem.StatisticalMechanics.Code.Walls.rc3_core.Part3
public import Def.StatisticalMechanics.Code.Walls.rc5_reflectinvolution.Part2
open Finset
open scoped StatMech


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/rc5_reflectinvolution.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech ConfigSpace

variable {α : Type*} [Fintype α] [DecidableEq α]


open Classical in


theorem rc5_reimerCardForm_iff_deficit (A B : Set (ConfigSpace α)) :
    StatMech.poc_ReimerCardForm A B ↔ rc5_deficit A B ≤ 0 := by
  rw [rmr_reimerCardForm_iff_inter]
  unfold rc5_deficit
  omega

open Classical in


theorem rc5_deficit_eq (A B : Set (ConfigSpace α)) :
    rc5_deficit A B =
      (#(Finset.univ.filter (fun ω : ConfigSpace α => ω ∈ disjointOccurrence A B)) : ℤ)
        - (#(Finset.univ.filter (fun ω : ConfigSpace α => ω ∈ A ∩ rmr_reflect B)) : ℤ) :=
  by rfl


end StatMech.Walls
