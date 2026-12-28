module
public import Def.v1.Atlas.LieGroups.code.GKModule.Part2
public import Def.v1.Atlas.LieGroups.code.Admissible.Part3
public import Lemma.Submodule.EqContinuousLinearEquivOfBijective.of.Bijective
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Def.v1.Atlas.LieGroups.code.GKModuleDefs
public import Structure.SemisimpleLieGroup.Type.Group.TopologicalSpace.IsTopologicalGroup.Type.LieRing.LieAlgebraReal.IsSemisimpleReal.Function.EqLieExp0One


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/GKModuleDefs.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open scoped ComplexOrder

instance (SG : SemisimpleLieGroup) : Group SG.G := SG.instGroup

instance (SG : SemisimpleLieGroup) : TopologicalSpace SG.G := SG.instTopologicalSpace

instance (SG : SemisimpleLieGroup) : IsTopologicalGroup SG.G := SG.instIsTopologicalGroup

instance (SG : SemisimpleLieGroup) : LieRing SG.𝔤 := SG.instLieRing

instance (SG : SemisimpleLieGroup) : LieAlgebra ℝ SG.𝔤 := SG.instLieAlgebra

end
