/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/AffineCoxeter/TransitiveAlcovesHelper.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Def.v1.Atlas.Buildings.code.Reflection.HyperplaneChambers.Part4
public import Theorem.v1.Atlas.Buildings.code.Reflection.WallSeparationCorollary
public import Def.v1.Atlas.Buildings.code.Reflection.AffineWeylGroups.Part3
public import Structure.AffineWeylGroup.AffineWeylGroupData.AffineReflectionGroup.EqArrangementReflGroupAffineArrangementData.EqLinearPartGroupReflGroupWeylGroupData
open scoped InnerProductSpace
open Set

public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace AffineReflectionGroup

variable (W : AffineReflectionGroup E)

end AffineReflectionGroup
end
