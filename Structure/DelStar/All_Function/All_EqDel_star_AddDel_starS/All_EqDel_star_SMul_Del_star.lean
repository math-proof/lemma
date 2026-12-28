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
public import Structure.DelbarStar.All_Function.All_EqDelbar_star_AddDelbar_starS.All_EqDelbar_star_SMul_Delbar_star
@[expose] public section
open DifferentialFormSpace


/-- The formal adjoint $\partial^*: \Omega^{p+1} \to \Omega^p$ of the Dolbeault
operator $\partial$. -/
structure DelStar
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (dol : DolbeaultOps (inst := inst)) where
  del_star : ∀ {p : ℕ}, Ω (p + 1) → Ω p
  del_star_add : ∀ {p : ℕ} (α β : Ω (p + 1)),
    del_star (α + β) = del_star α + del_star β
  del_star_smul : ∀ {p : ℕ} (r : ℝ) (α : Ω (p + 1)),
    del_star (r • α) = r • del_star α
