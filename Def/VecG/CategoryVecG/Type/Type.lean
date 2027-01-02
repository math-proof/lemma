module

public import Def.v1.Atlas.TensorCategories.code.Twists.Part5

@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/38aec033/v1/Atlas/TensorCategories/code/Twists.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

open CategoryTheory

/-- Placeholder category instance on `VecG k G`. -/
noncomputable def VecG.instCategory.{u} (k : Type u) [Field k] (G : Type u) [Group G] :
    Category.{u} (VecG k G) := sorry
