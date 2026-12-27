/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/CompactSubgroups.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.Buildings.code.Building.Affine.Part2
public import Def.v1.Atlas.Buildings.code.BNPair.ParabolicDefs.Part2
public import Theorem.Nat.NonemptyBruhatCell
public import Def.v1.Atlas.Buildings.code.Building.CompactSubgroups
@[expose] public section


namespace CompactSubgroups

variable {G : Type*} [Group G] {B_idx : Type*} {M : CoxeterMatrix B_idx}
/-- Alias: every bounded subgroup is conjugate-contained in a vertex-stabilizer parabolic. -/
structure IsSpecialVertex (M : CoxeterMatrix B_idx)
    (linearPart : M.Group →* M.Group) (s₀ : B_idx) : Prop where
  surjective : ∀ wbar : M.Group, wbar ∈ Set.range linearPart →
    ∃ w : M.Group,
      w ∈ (Subgroup.closure
        (M.toCoxeterSystem.simple '' (Set.univ \ {s₀})) : Set M.Group) ∧
      linearPart w = wbar

end CompactSubgroups
