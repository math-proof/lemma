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
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part9
public import Structure.HasGreenOperatorDecomp.All_Function.All_Function.All_Eq_0.All_Eq_Add_Neg.All_Eq_Add_Neg.All_Eq.All_Eq_Add.All_Eq_Add.All_Eq_SMul.All_Eq_SMul.All_FunctionIsSobolevRegularSSob.All_FunctionIsSobolevRegularSSob.All_EqInner.All_Eq_0.All_Eq_0
@[expose] public section
open DifferentialFormSpace


/-- The formal adjoint $\bar\partial^*: \Omega^{p+1} \to \Omega^p$ of the Dolbeault
operator $\bar\partial$. -/
structure DelbarStar
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (dol : DolbeaultOps (inst := inst)) where
  delbar_star : ∀ {p : ℕ}, Ω (p + 1) → Ω p
  delbar_star_add : ∀ {p : ℕ} (α β : Ω (p + 1)),
    delbar_star (α + β) = delbar_star α + delbar_star β
  delbar_star_smul : ∀ {p : ℕ} (r : ℝ) (α : Ω (p + 1)),
    delbar_star (r • α) = r • delbar_star α
