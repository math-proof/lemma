/- https://github.com/facebookresearch/atlas-lean/blob/38aec033/v1/Atlas/TensorCategories/code/Twists.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.VecG.«@MonoidalCategory_InstCategory».Type.Type
public import Instance.Category.VecG

@[expose] public section

open CategoryTheory

universe u

/-- Typeclass instance registering the monoidal category structure on `VecG k G`. -/
noncomputable instance (k : Type u) [Field k] (G : Type u) [Group G] :
    MonoidalCategory (VecG k G) := VecG.instMonoidalCategory k G
