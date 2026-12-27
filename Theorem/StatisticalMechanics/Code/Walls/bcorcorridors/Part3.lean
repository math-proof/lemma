module
import all Def.StatisticalMechanics.Code.Walls.bcorcorridors.Part2
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Lattice.PlanarDual.Part10
public import Theorem.StatisticalMechanics.Code.Lattice.StraightWalk.Part4
public import Def.StatisticalMechanics.Code.Walls.bcorcorridors.Part2
open Set SimpleGraph
open StatMech StatMech.Lattice


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bcorcorridors.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

set_option linter.style.longLine false

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 4000

set_option maxHeartbeats 800000


@[simp] theorem bcor_reflFun_apply (a b : ℤ) :
    bcor_reflFun ![a, b] = ![a, -b] := by
  funext i; fin_cases i <;> simp [bcor_reflFun]


end StatMech.Walls
