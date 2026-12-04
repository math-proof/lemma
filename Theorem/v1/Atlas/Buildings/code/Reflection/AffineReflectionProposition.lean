/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/AffineReflectionProposition.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Def.v1.Atlas.Buildings.code.AffineCoxeter.AffineWeylBook.Part2
set_option maxHeartbeats 800000

open scoped InnerProductSpace
open Set

public section

namespace AffineReflectionGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (W : AffineReflectionGroup E)

end AffineReflectionGroup
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end
