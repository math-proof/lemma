/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RayClassFields.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import Def.v1.Atlas.NumberTheoryI.code.RayClassFields.Part2


public noncomputable section

open scoped NumberField

namespace RayClassField

variable {K : Type*} [Field K] [NumberField K]

@[ext]
structure SimpleModulus (K : Type*) [Field K] [NumberField K] where
  finite_part : Ideal (NumberField.RingOfIntegers K)
  infinite_part : Set (NumberField.InfinitePlace K)
  real_places : ∀ v ∈ infinite_part, v.IsReal

end RayClassField
end
