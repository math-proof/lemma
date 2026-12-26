module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Onsager.ShermanBucketCancellation.Part2
public import Theorem.StatisticalMechanics.Code.Onsager.KWSpectral.Part2
public import Theorem.StatisticalMechanics.Code.Onsager.ShermanConvergence


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Onsager/ShermanConvergence.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Onsager

open Matrix BigOperators

variable {E : Type*} [Fintype E] [DecidableEq E]

noncomputable def ons_ShermanRadius (L : ℕ) [NeZero L] : ℝ :=
  (2 * (Fintype.card (ons_Dart L) : ℝ) ^ 2)⁻¹

end StatMech.Onsager
