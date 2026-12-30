/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/SkewPrimitive.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.TensorCategories.code.CoradicalFiltration.Part8
public import Theorem.Category.Atlas.v1.TensorCategories.code.CoradicalFiltration
@[expose] public section

open scoped TensorProduct
open Coalgebra

universe u v

variable {R : Type u} {H : Type v}
variable [CommRing R] [AddCommGroup H] [Module R H] [Coalgebra R H]


/-- Definition 1.24.6: an element `x` in a coalgebra is `(g, h)`-skew-primitive when its
comultiplication satisfies `Δ x = x ⊗ g + h ⊗ x`. -/
abbrev def_1_24_6 (g h x : H) : Prop :=
  Submodule.IsSkewPrimitive (R := R) g h x

