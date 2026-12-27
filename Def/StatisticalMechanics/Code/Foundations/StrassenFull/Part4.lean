module
public import Theorem.StatisticalMechanics.Code.Foundations.Strassen
public import Instance.StatisticalMechanics.Code.Foundations.StrassenFull.Part2
open MeasureTheory Finset
open scoped RealInnerProductSpace
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Foundations/StrassenFull.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

section ConfigSpace

variable {E : Type*} [Fintype E] [DecidableEq E]

open ConfigSpace Transport


@[expose]
noncomputable def mass (μ : Measure (ConfigSpace E)) (ω : ConfigSpace E) : ℝ :=
  (μ {ω}).toReal

end ConfigSpace
end StatMech
