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
@[expose] public section
open DifferentialFormSpace


/-- Data witnessing that on a Kähler manifold, $\bar\square$ and $\Delta$ preserve the
$(p,q)$ bigrading, and that every harmonic form decomposes into harmonic $(p,q)$-components. -/
structure KahlerBigradedData
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (cod : Codifferential (inst := inst))
    (dol : DolbeaultOps (inst := inst))
    (dol_lap : DolbeaultLaplacian dol cod)
    {J : AlmostComplexStr (inst := inst)}
    {n : ℕ}
    (bg : HasBigrading J n) where
  box_bar_preserves_bidegree :
    ∀ (k p' q' : ℕ) (h : p' + q' = k + 1) (ω : bg.Ω_pq p' q'),
      ∃ ω' : bg.Ω_pq p' q',
        cast (congrArg Ω h) (bg.incl p' q' ω') =
          dol_lap.box_bar (cast (congrArg Ω h) (bg.incl p' q' ω))


  laplacian_preserves_bidegree :
    ∀ (k p' q' : ℕ) (h : p' + q' = k + 1) (ω : bg.Ω_pq p' q'),
      ∃ ω' : bg.Ω_pq p' q',
        cast (congrArg Ω h) (bg.incl p' q' ω') =
          laplacian cod (cast (congrArg Ω h) (bg.incl p' q' ω))

  harmonic_bigrading_decomposition :
    ∀ {k : ℕ} (h_form : Ω (k + 1)) (_h_harmonic : laplacian cod h_form = 0),
      ∃ (component : Fin (k + 2) → Ω (k + 1)),
        (∀ (j : Fin (k + 2)),
          ∃ (ω : bg.Ω_pq j.val (k + 1 - j.val)),
            cast (congrArg Ω (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.isLt)))
              (bg.incl j.val (k + 1 - j.val) ω) = component j) ∧
        (∀ j, dol.del (component j) = 0) ∧
        (∀ j, dol.delbar (component j) = 0) ∧
        (∀ j, laplacian cod (component j) = 0) ∧
        h_form = Finset.univ.sum component
