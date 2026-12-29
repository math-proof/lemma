module
public import Theorem.StatisticalMechanics.Code.Foundations.Strassen
public import Theorem.StatisticalMechanics.Code.Foundations.StrassenFull.Part4
open MeasureTheory Finset
open scoped RealInnerProductSpace
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false


public section
noncomputable section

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



instance : DecidableRel ((· ≤ ·) : ConfigSpace E → ConfigSpace E → Prop) :=
  fun _ _ => Fintype.decidableForallFintype

end ConfigSpace
end StatMech
