module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Foundations.MaximalErgodicGarsia
public import Theorem.StatisticalMechanics.Code.Foundations.BirkhoffPointwise.Part3
open MeasureTheory Filter Finset Function MeasurableSpace
open scoped Topology ENNReal


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Foundations/BirkhoffPointwise.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace BirkhoffAE

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α} {f : α → ℝ}


variable [IsFiniteMeasure μ]


@[expose]
noncomputable def birkhoffLimit (T : α → α) (f : α → ℝ) (x : α) : ℝ := (fStar T f x).toReal


end BirkhoffAE
end StatMech
