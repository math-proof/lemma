module
import all Def.StatisticalMechanics.Code.FrontierA.Z2GaugeMultibondAdapter
public import Theorem.StatisticalMechanics.Code.FrontierA.Z2GaugeWilsonAffine.Part3
public import Def.StatisticalMechanics.Code.FrontierA.Z2GaugeMultibondAdapter
open scoped BigOperators symmDiff
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/Z2GaugeMultibondAdapter.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

noncomputable section

variable {E P V : Type*} [Fintype E] [DecidableEq E]
  [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]


@[simp] theorem mem_multibondCut (ends : P → V × V) (s : V → Bool) (p : P) :
    p ∈ multibondCut ends s ↔ s (ends p).1 ≠ s (ends p).2 := by
  simp [multibondCut]


end
end StatMech.FrontierA
