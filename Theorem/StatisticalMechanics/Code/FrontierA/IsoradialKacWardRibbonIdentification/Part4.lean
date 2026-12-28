module
import all Def.StatisticalMechanics.Code.FrontierA.IsoradialKacWardRibbonIdentification.Part2
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialKacWardFormanProduct
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialCellularRibbonDuality.Part2
public import Def.StatisticalMechanics.Code.FrontierA.IsoradialKacWardRibbonIdentification.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/IsoradialKacWardRibbonIdentification.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

open Finset

open scoped BigOperators

variable {V E D Q : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
  [Fintype Q] [DecidableEq Q]


theorem matrix_det_eq_sum_permutationTerm (matrix : Matrix Q Q Complex) :
    matrix.det =
      ∑ sigma : Equiv.Perm Q, matrixDetPermutationTerm matrix sigma := by
  rw [Matrix.det_apply]
  rfl


end StatMech.FrontierA
