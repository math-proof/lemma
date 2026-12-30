module
public import Theorem.StatisticalMechanics.Code.Walls.rmr_reflectinvolution.Part2
public import Theorem.StatisticalMechanics.Code.Walls.rc3_core.Part3
open Finset
open scoped StatMech


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/rc4_keyflipiscompl.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

open StatMech ConfigSpace

variable {α : Type*}


@[expose]
def rc4_differ (k : ConfigSpace α × ConfigSpace α) : Type _ := {a : α // k.1 a ≠ k.2 a}

end StatMech.Walls
