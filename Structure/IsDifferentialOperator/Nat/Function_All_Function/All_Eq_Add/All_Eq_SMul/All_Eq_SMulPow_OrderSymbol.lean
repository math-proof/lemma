/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part5
@[expose] public section
open DifferentialFormSpace


/-- A linear differential operator $L: \Omega^{p+1} \to \Omega^{p+1}$ of order `order`
equipped with its principal symbol $\sigma_k(L)(\xi)$ that is homogeneous of degree
`order` in $\xi$. -/
structure IsDifferentialOperator
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (L : ∀ {p : ℕ}, Ω (p + 1) → Ω (p + 1)) where
  order : ℕ
  symbol : Ω 1 → (∀ {p : ℕ}, Ω (p + 1) → Ω (p + 1))
  L_add : ∀ {p : ℕ} (α β : Ω (p + 1)), L (α + β) = L α + L β
  L_smul : ∀ {p : ℕ} (r : ℝ) (α : Ω (p + 1)), L (r • α) = r • L α
  symbol_homogeneous : ∀ (r : ℝ) (ξ : Ω 1) {p : ℕ} (α : Ω (p + 1)),
    symbol (r • ξ) α = r ^ order • symbol ξ α
