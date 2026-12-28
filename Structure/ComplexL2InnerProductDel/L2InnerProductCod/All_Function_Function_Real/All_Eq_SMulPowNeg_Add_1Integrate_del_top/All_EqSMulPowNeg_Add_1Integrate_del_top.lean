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
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part10
public import Structure.ComplexL2InnerProduct.L2InnerProductCod.All_Function_Function_Real.All_Eq_SMulPowNeg_Add_1Integrate_delbar_top.All_EqSMulPowNeg_Add_1Integrate_delbar_top
@[expose] public section
open DifferentialFormSpace


/-- The $\partial$-counterpart of `ComplexL2InnerProduct`: an $L^2$ inner product
compatible with the Dolbeault $\partial$ operator and its formal adjoint $\partial^*$. -/
structure ComplexL2InnerProductDel
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (cod : @Codifferential Ω VF inst)
    (dol : DolbeaultOps (inst := inst))
    (ds : DelStar dol)
    extends L2InnerProduct cod where
  integrate_del_top : ∀ {p : ℕ}, Ω p → Ω (p + 1) → ℝ
  stokes_del_leibniz : ∀ {p : ℕ} (α : Ω p) (β : Ω (p + 1)),
    inner (dol.del α) β = (-1 : ℝ)^(p + 1) • integrate_del_top α β
  h_del_star_sign : ∀ {p : ℕ} (α : Ω p) (β : Ω (p + 1)),
    (-1 : ℝ)^(p + 1) • integrate_del_top α β = inner α (ds.del_star β)
