module
public import Def.UFunctionCocycle2_00005FK_0002E3FiberFunctor_00005FVecG.Type.Type
open TensorCategories
public section


/- https://github.com/facebookresearch/atlas-lean/blob/38aec033/v1/Atlas/TensorCategories/code/Twists.lean#L599-L616 -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u


/-- Two 2-cocycles produce monoidally isomorphic fiber functors on `Vec_G` iff they
are cohomologous. -/
theorem cocycleToFiberFunctor_iso_iff_cohomologous :
  ∀ (k : Type u) [Field k] (G : Type u) [Group G] (J₁ J₂ : Cocycle2 G kˣ),
    MonoidalFiberFunctorIsomorphic k (VecG k G)
      (cocycleToFiberFunctor k G J₁) (cocycleToFiberFunctor k G J₂) ↔
    Cohomologous2 G kˣ J₁.val J₂.val := by sorry


/-- Every fiber functor on `Vec_G` is monoidally isomorphic to one coming from a
2-cocycle: surjectivity of the cocycle-to-fiber-functor map. -/
theorem cocycleToFiberFunctor_surj :
  ∀ (k : Type u) [Field k] (G : Type u) [Group G] (FF : FiberFunctor k (VecG k G)),
    ∃ J : Cocycle2 G kˣ,
      MonoidalFiberFunctorIsomorphic k (VecG k G) FF (cocycleToFiberFunctor k G J) := by sorry
