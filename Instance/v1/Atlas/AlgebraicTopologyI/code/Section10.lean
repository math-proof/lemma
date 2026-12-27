module
public import Mathlib
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section1.Part3
public import Lemma.Set.Atlas.v1.AlgebraicTopologyI.code.Section1
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section5
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section11
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.LocalityPrinciple
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section5.Part6
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section11
public import Def.v1.Atlas.AlgebraicTopologyI.code.LocalityPrinciple.Part6
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section10.Part3
open CategoryTheory CategoryTheory.Limits AlgebraicTopologyI


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section10.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace Excision

open AlgebraicTopology Set

noncomputable section

/-- The inclusion of small singular chains into all singular chains is a monomorphism. -/
instance smallSingularInclusion_mono (X : Type) [TopologicalSpace X]
    (𝒜 : Set (Set X)) : Mono (LocalityPrinciple.smallSingularInclusion (TopCat.of X) 𝒜) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  exact ConcreteCategory.mono_of_injective _
    ((LocalityPrinciple.singularChainsLift_injective (TopCat.of X) i).comp Subtype.val_injective)


end
end Excision
