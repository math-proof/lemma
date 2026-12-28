module
import all Def.StatisticalMechanics.Code.FK.FiniteVolumeShift.Part5
public import Mathlib
public import Theorem.StatisticalMechanics.Code.FK.TranslationInvariance.Part5
public import Def.StatisticalMechanics.Code.FK.FiniteVolumeShift.Part5
open MeasureTheory Filter Topology SimpleGraph Set
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/FiniteVolumeShift.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

open StatMech.Lattice

variable {d : ℕ}


@[simp] theorem fvs_transEquiv_val (d m : ℕ) (v : Site d) (x : boxVerts d m) :
    (fvs_transEquiv d m v x : Site d) = (x : Site d) + v := by rfl


end FK
end StatMech
