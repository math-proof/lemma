/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/BasedRings.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.TensorCategories.code.GrothendieckRingCategorical.Part4
public import Theorem.Category.Atlas.v1.TensorCategories.code.GrothendieckRingCategorical
public import Lemma.Category.Atlas.v1.TensorCategories.code.GradedVec
public import Theorem.Category.Atlas.v1.TensorCategories.code.TannakaReconstruction
public import Theorem.v1.Atlas.TensorCategories.code.GradedVec.Part6
public import Structure.v1.Atlas.TensorCategories.code.TannakaReconstruction
public import Def.v1.Atlas.TensorCategories.code.BasedRings
public import Structure.BasedRingDef.ZPlusRingDef.Function.All_EqStarStar.All_Eq_IteEq_Star_10.All_Eq

@[expose] public section

open Finset


/-- A based ring is unital if the basis contains `1`, i.e. `I₀` is a singleton. -/
def BasedRingDef.IsUnital {ι : Type*} [DecidableEq ι] (B : BasedRingDef ι) : Prop :=
  ∃ u : ι, B.I₀ = {u}

