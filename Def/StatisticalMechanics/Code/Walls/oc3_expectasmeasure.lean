module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Inequalities.OSSS.Part6
public import Theorem.StatisticalMechanics.Code.Walls.oc3_vcubeprob
public import Theorem.StatisticalMechanics.Code.Walls.oc3_expectasmeasure
open scoped BigOperators ENNReal
open Finset MeasureTheory
open StatMech.OSSS
set_option linter.style.longLine false
set_option linter.unusedSectionVars false


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/oc3_expectasmeasure.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Walls

variable {E : Type*} [Fintype E] [DecidableEq E]


noncomputable def oc3_siteMeasure (ν : E → Bool → ℝ) (hν : IsProbWeight ν) (e : E) :
    Measure Bool :=
  (PMF.ofFintype (fun b => ENNReal.ofReal (ν e b)) (oc3_siteSum ν hν e)).toMeasure


end Walls
end StatMech
