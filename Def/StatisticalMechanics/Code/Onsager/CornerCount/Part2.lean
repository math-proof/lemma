module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Onsager.WindingAssembly.Part2
public import Theorem.StatisticalMechanics.Code.Onsager.CornerCount


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Onsager/CornerCount.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Onsager.CornerCount

open StatMech.Onsager.WindingAssembly

open StatMech.Onsager.SplitConstruction


@[expose]
def cornerBalanceL (V : List Pt) : ℤ := (turnList V).sum


end StatMech.Onsager.CornerCount
