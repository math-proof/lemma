module
public import Theorem.StatisticalMechanics.Code.Foundations.ProductMeasure.Part2
public import Theorem.StatisticalMechanics.Code.Inequalities.Pivotal.Part2
public import Structure.StatisticalMechanics.Code.Inequalities.OSSS
open scoped BigOperators
open Finset
set_option linter.style.longLine false


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Inequalities/OSSS.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace OSSS

variable {E : Type*} [Fintype E] [DecidableEq E]


def pt (b : Bool) : Bool → ℝ := fun c => if c = b then 1 else 0

end OSSS
end StatMech
