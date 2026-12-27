module
public import Theorem.StatisticalMechanics.Code.BeffaraDC.RussoHamming.Part2
public import Theorem.StatisticalMechanics.Code.BeffaraDC.FiniteMoments


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/BeffaraDC/FiniteMoments.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace BeffaraDC

open ConfigSpace Function Finset

variable {E : Type*} [Fintype E] [DecidableEq E]


@[expose]
noncomputable def hammingMoment (p : ℝ) (A : Set (ConfigSpace E)) (d : ℕ) : ℝ :=
  expect p (fun ω => (hammingToSet A ω : ℝ) ^ d)


end BeffaraDC
end StatMech
