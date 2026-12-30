module
import all Def.StatisticalMechanics.Code.OSSS.AdaptiveCausalKernel.Part14
import all Def.StatisticalMechanics.Code.OSSS.AdaptiveCausalKernel.Part15
public import Theorem.StatisticalMechanics.Code.OSSS.AdaptiveCodingLaw.Part3
public import Theorem.StatisticalMechanics.Code.OSSS.AdaptiveTau
public import Theorem.StatisticalMechanics.Code.OSSS.AdaptDisintegration.Part4
public import Theorem.StatisticalMechanics.Code.OSSS.PredictableTreeQuery
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Def.StatisticalMechanics.Code.OSSS.AdaptiveCausalKernel.Part15
open scoped BigOperators
open MeasureTheory
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/OSSS/AdaptiveCausalKernel.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace OSSS

namespace AdaptiveCausalKernel

open Coding Monotonic

variable {E : Type*} [Fintype E] [DecidableEq E]


lemma bitWeight_false_add_true (q : ℝ) : bitWeight q false + bitWeight q true = 1 := by
  simp [bitWeight]

lemma independentWeight_sum_base (a q : ℝ) (target : Bool) :
    independentWeight a q false target + independentWeight a q true target =
      bitWeight q target := by
  unfold independentWeight
  rw [← add_mul, bitWeight_false_add_true, one_mul]


end AdaptiveCausalKernel
end OSSS
end StatMech
