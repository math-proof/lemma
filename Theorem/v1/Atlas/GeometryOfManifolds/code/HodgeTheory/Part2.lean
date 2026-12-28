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
public import Theorem.v1.Atlas.GeometryOfManifolds.code.HodgeTheory
public import Structure.HasBigrading.Function_FunctionNat.All_Function.All_InjectiveIncl.All_Function_Function.All_Eq_AddInclS.All.All_EqIncl.All_Eq_CastCongrArg.All_FunctionLe_Mul2_Function.All_Any_Eq_Cast_Star_total_Incl
public import Structure.KahlerBigradedData.All_Any_Eq_BoxBarDol_lapCastCongrArg.All_Any_Eq_LaplacianCodCastCongrArg.All_Any_AndAll_Any_EqCastCongrArg_AddSubCancel'MpLtSuccIffIsLt_InclBgVal_SubAdd_1
set_option autoImplicit false

open DifferentialFormSpace

public section

/-- On a Kähler manifold, the Laplacian $\Delta$ preserves the Hodge $(p,q)$ bigrading,
deduced from the fact that $\bar\square$ preserves it and $\Delta = 2\bar\square$. -/
theorem laplacian_preserves_bidegree
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [HasLieBracket Ω VF]
    (S : SymplecticManifold Ω VF)
    (J' : AlmostComplexStr (inst := inst))
    (hK : IsKahler S J')
    (cod : Codifferential (inst := inst))
    (dol : DolbeaultOps (inst := inst))
    (dol_lap : DolbeaultLaplacian dol cod)
    {J : AlmostComplexStr (inst := inst)}
    {n : ℕ}
    (bg : HasBigrading J n)

    (h_box_bar_pres : ∀ (k p' q' : ℕ) (h : p' + q' = k + 1) (ω : bg.Ω_pq p' q'),
      ∃ ω' : bg.Ω_pq p' q',
        cast (congrArg Ω h) (bg.incl p' q' ω') =
          dol_lap.box_bar (cast (congrArg Ω h) (bg.incl p' q' ω)))

    (h_two_box_bar : ∀ {p : ℕ} (α : Ω (p + 1)),
      dol_lap.box_bar α + dol_lap.box_bar α = laplacian cod α)
    (k : ℕ) (p' q' : ℕ) (h : p' + q' = k + 1) (ω : bg.Ω_pq p' q') :
    ∃ ω' : bg.Ω_pq p' q',
      cast (congrArg Ω h) (bg.incl p' q' ω') =
        laplacian cod (cast (congrArg Ω h) (bg.incl p' q' ω)) := by

  obtain ⟨ω₁, hω₁⟩ := h_box_bar_pres k p' q' h ω


  have hΔ : laplacian cod (cast (congrArg Ω h) (bg.incl p' q' ω)) =
    dol_lap.box_bar (cast (congrArg Ω h) (bg.incl p' q' ω)) +
    dol_lap.box_bar (cast (congrArg Ω h) (bg.incl p' q' ω)) :=
    (box_bar_eq_half_laplacian S J' hK dol_lap (h_two_box_bar := h_two_box_bar) _).symm

  rw [← hω₁] at hΔ

  refine ⟨bg.pq_add p' q' ω₁ ω₁, ?_⟩

  rw [hΔ]

  have h_add : bg.incl p' q' (bg.pq_add p' q' ω₁ ω₁) =
    bg.incl p' q' ω₁ + bg.incl p' q' ω₁ := bg.incl_add p' q' ω₁ ω₁

  have h_cast_add : ∀ {m n : ℕ} (heq : m = n) (a b : Ω m),
    cast (congrArg Ω heq) (a + b) = cast (congrArg Ω heq) a + cast (congrArg Ω heq) b := by
    intro m n heq; subst heq; intros; rfl
  rw [h_add, h_cast_add h]


