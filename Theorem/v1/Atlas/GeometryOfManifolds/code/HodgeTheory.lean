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
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part4
public import Class.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.KahlerWellsIdentities.All_EqAddDel_DelbarStarDol_lap_DelbarStar_DelDol_0.All_EqAddDelbar_DelStarDol_lap_DelStar_DelbarDol_0.All_EqSub_AddDelbar_DelbarStarDol_lap_DelbarStar_DelbarDol_0
set_option autoImplicit false

open DifferentialFormSpace

public section

/-- Restatement of $2\bar\square = \Delta$ on Kähler manifolds (given as a hypothesis here)
in the form $\bar\square \alpha + \bar\square \alpha = \Delta \alpha$. -/
theorem box_bar_eq_half_laplacian
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [HasLieBracket Ω VF]
    (_S : SymplecticManifold Ω VF)
    (_J : AlmostComplexStr (inst := inst))
    (_hK : IsKahler _S _J)
    {dol : DolbeaultOps (inst := inst)}
    {cod : @Codifferential Ω VF inst}
    (dol_lap : DolbeaultLaplacian dol cod)

    (h_two_box_bar : ∀ {p : ℕ} (α : Ω (p + 1)),
      dol_lap.box_bar α + dol_lap.box_bar α = laplacian cod α
)
    {p : ℕ} (α : Ω (p + 1)) :
    dol_lap.box_bar α + dol_lap.box_bar α = laplacian cod α :=
  h_two_box_bar α


