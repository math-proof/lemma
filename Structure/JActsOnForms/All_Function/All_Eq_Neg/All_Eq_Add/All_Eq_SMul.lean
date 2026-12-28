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
public import Theorem.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part2
public import Structure.LefschetzOp.All_Function.All_Eq_DInst
public import Structure.DualLefschetz.All_Function
@[expose] public section
open DifferentialFormSpace


/-- An action of the almost-complex structure $J$ on differential forms:
an $\mathbb{R}$-linear involution-up-to-sign $J: \Omega^p \to \Omega^p$ with $J^2 = -\mathrm{id}$. -/
structure JActsOnForms
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (J : AlmostComplexStr (inst := inst)) where
  J_form : ∀ {p : ℕ}, Ω p → Ω p
  J_form_sq : ∀ {p : ℕ} (α : Ω p), J_form (J_form α) = -(α)
  J_form_add : ∀ {p : ℕ} (α β : Ω p), J_form (α + β) = J_form α + J_form β
  J_form_smul : ∀ {p : ℕ} (r : ℝ) (α : Ω p), J_form (r • α) = r • J_form α
