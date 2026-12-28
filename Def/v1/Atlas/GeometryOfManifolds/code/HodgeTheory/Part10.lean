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
public import Structure.DelStar.All_Function.All_EqDel_star_AddDel_starS.All_EqDel_star_SMul_Del_star
public import Class.HasLaplacianGreenDecomp.FunctionNat.Type.DifferentialFormSpace.Codifferential

@[expose] public section

set_option autoImplicit false

open DifferentialFormSpace


/-- Two forms $\alpha_1, \alpha_2$ are de Rham cohomologous if they differ by an exact form:
$\alpha_1 - \alpha_2 = d\gamma$ for some $\gamma$. -/
def IsDRCohomologous
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    {k : ℕ} (α₁ α₂ : Ω (k + 1)) : Prop :=
  ∃ (γ : Ω k), α₁ - α₂ = inst.d γ


/-- A form $\alpha \in \Omega^{p+q}$ is a pure $(p,q)$-form if it lies in the image of
the inclusion $\Omega^{p,q} \hookrightarrow \Omega^{p+q}$. -/
def HasBigrading.is_pq_form
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    {J : AlmostComplexStr (inst := inst)} {n : ℕ}
    (bg : HasBigrading J n) (p q : ℕ) (α : Ω (p + q)) : Prop :=
  ∃ β : bg.Ω_pq p q, bg.incl p q β = α

/-- The Hodge star restricted to the bigraded piece $\Omega^{p,q}$, with image in
$\Omega^{n-q, n-p}$. -/
noncomputable def HasBigrading.star_pq
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    {J : AlmostComplexStr (inst := inst)} {n : ℕ}
    (bg : HasBigrading J n)
    {p q : ℕ} (hp : p ≤ n) (hq : q ≤ n)
    (β : bg.Ω_pq p q) : bg.Ω_pq (n - q) (n - p) :=
  by
    have h : ∃ γ : bg.Ω_pq (n - q) (n - p),
        bg.incl (n - q) (n - p) γ = cast (congrArg Ω (by omega))
          (bg.star_total (by omega : p + q ≤ 2 * n) (bg.incl p q β)) := by
      obtain ⟨a, b, c, ha, hb, habc, γ, hγ⟩ := bg.star_abc_decomp hp hq β
      have hx : a + (n - a - b - c) = n - q := by omega
      have hy : b + (n - a - b - c) = n - p := by omega
      exact ⟨cast (by rw [hx, hy]) γ, by rw [bg.incl_cast hx hy γ, hγ, cast_cast]⟩
    exact h.choose


