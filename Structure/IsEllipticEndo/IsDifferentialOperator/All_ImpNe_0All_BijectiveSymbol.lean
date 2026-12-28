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
public import Structure.IsElliptic.Nat.Function_FunctionΓEΓF.All_Eq_Add.All_Eq_SMul.All_Eq_SMulPow_OrderSymbol.All_FunctionNe_0BijectiveSymbol
@[expose] public section
open DifferentialFormSpace


/-- An elliptic differential endomorphism $L: \Omega^{p+1} \to \Omega^{p+1}$:
a differential operator whose principal symbol is bijective at every nonzero covector. -/
structure IsEllipticEndo
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (L : ∀ {p : ℕ}, Ω (p + 1) → Ω (p + 1))
    extends IsDifferentialOperator (inst := inst) L where
  elliptic : ∀ (ξ : Ω 1), ξ ≠ 0 → ∀ {p : ℕ}, Function.Bijective (symbol ξ (p := p))
