module

public import Def.v1.Atlas.TensorCategories.code.Twists.Part4
public import Instance.MonoidalCategory.VecG
public import Instance.Abelian.VecG

@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/38aec033/v1/Atlas/TensorCategories/code/Twists.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

open TensorCategories

/-- Construction of a fiber functor on `Vec_G` from a 2-cocycle `G × G → k×`. -/
noncomputable def cocycleToFiberFunctor.{u}
    (k : Type u) [Field k]
    (G : Type u) [Group G] :
    Cocycle2 G kˣ → FiberFunctor k (VecG k G) := sorry
