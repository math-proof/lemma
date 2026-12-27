module
import all Def.StatisticalMechanics.Code.FK.EsCorrelations
public import Mathlib
public import Theorem.StatisticalMechanics.Code.FK.EdwardsSokal.Part7
public import Theorem.StatisticalMechanics.Code.FK.RandomCluster.Part6
public import Def.StatisticalMechanics.Code.FK.EsCorrelations
open scoped BigOperators
set_option linter.style.show false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/EsCorrelations.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]


theorem isingSpin_mul (a b : Fin 2) :
    isingSpin a * isingSpin b = 2 * (if a = b then 1 else 0) - 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [isingSpin]


end FK
end StatMech
