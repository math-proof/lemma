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
public import Structure.IsDifferentialOperator.Nat.Function_All_Function.All_Eq_Add.All_Eq_SMul.All_Eq_SMulPow_OrderSymbol
@[expose] public section
open DifferentialFormSpace


/-- A general elliptic operator $L: \Gamma E \to \Gamma F$: a linear operator
whose principal symbol $\sigma(L)(\xi)$ is a bijection for every nonzero $\xi$. -/
structure IsElliptic
    {ΓE : Type*} {ΓF : Type*} {T : Type*}
    [AddCommGroup ΓE] [Module ℝ ΓE]
    [AddCommGroup ΓF] [Module ℝ ΓF]
    [AddCommGroup T] [Module ℝ T]
    (L : ΓE → ΓF) where
  order : ℕ
  symbol : T → (ΓE → ΓF)
  L_add : ∀ (s t : ΓE), L (s + t) = L s + L t
  L_smul : ∀ (r : ℝ) (s : ΓE), L (r • s) = r • L s
  symbol_homogeneous : ∀ (r : ℝ) (ξ : T) (s : ΓE),
    symbol (r • ξ) s = r ^ order • symbol ξ s
  elliptic : ∀ (ξ : T), ξ ≠ 0 → Function.Bijective (symbol ξ)
