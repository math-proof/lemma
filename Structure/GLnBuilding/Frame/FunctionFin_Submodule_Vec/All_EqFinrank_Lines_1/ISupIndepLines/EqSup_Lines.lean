/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLn.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.RelClasses
public import Mathlib.Data.Matrix.Basic
public import Def.v1.Atlas.Buildings.code.SphericalBuilding.GLn
@[expose] public section


namespace GLnBuilding

variable (k : Type*) [Field k] (n : ℕ)
/-- A frame of $k^n$: an ordered direct-sum decomposition $k^n = L_1 \oplus \cdots \oplus L_n$
into $n$ lines. -/
structure Frame where
  lines : Fin n → Submodule k (Vec k n)
  one_dim : ∀ i, Module.finrank k (lines i) = 1
  indep : iSupIndep lines
  spanning : ⨆ i, lines i = ⊤

end GLnBuilding
