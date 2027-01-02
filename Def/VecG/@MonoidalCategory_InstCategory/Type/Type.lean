module

public import Def.VecG.CategoryVecG.Type.Type

@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/38aec033/v1/Atlas/TensorCategories/code/Twists.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

open CategoryTheory

/-- Placeholder monoidal category instance on `VecG k G`. -/
noncomputable def VecG.instMonoidalCategory.{u} (k : Type u) [Field k] (G : Type u) [Group G] :
    @MonoidalCategory (VecG k G) (VecG.instCategory k G) := sorry
