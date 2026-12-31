module
public import Mathlib
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section1.Part3
public import Lemma.Set.Atlas.v1.AlgebraicTopologyI.code.Section1
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section5
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section11
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.LocalityPrinciple
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section5.Part6
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section11
public import Def.v1.Atlas.AlgebraicTopologyI.code.LocalityPrinciple.Part5
public import Instance.PreservesMonomorphisms
public import Abbrev.SphereHomology.TopCat_ChainComplexAddCommGrpCatNat
open CategoryTheory CategoryTheory.Limits AlgebraicTopologyI


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section10.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace SphereHomology

open AlgebraicTopology

noncomputable section

/-- The chain-level inclusion `C_*(A) → C_*(X)` for a subspace `A ⊆ X` (local copy of
`subspaceChainInclusion` in the `SphereHomology` namespace). -/
@[expose]
def inclChain (X : Type) [TopologicalSpace X] (A : Set X) :
    singularChainZF.obj (TopCat.of A) ⟶ singularChainZF.obj (TopCat.of X) :=
  singularChainZF.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)


end
end SphereHomology
