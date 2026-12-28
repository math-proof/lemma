/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/TKernel.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coxeter.Length
public import Def.v1.Atlas.Buildings.code.BNPair.Basic
public import Structure.BNPairAxioms.All_Imp_SubsetSetMulBruhatCellSBp_BruhatCell_Mul_SimpleToCoxeterSystem.All_Imp_SubsetSetMulBruhatCellSBp_UnionBruhatCellS.All_ImpEqU3A0Bp_SimpleToCoxeterSystem
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Def.v1.Atlas.Buildings.code.BNPair.TKernel

@[expose] public section

set_option linter.unusedSectionVars false

variable {G : Type*} [Group G] {B_idx : Type*} {M : CoxeterMatrix B_idx}
variable (bp : BNPair G M)


/-- $T$ is normal in $N$, since $T = \ker \pi$ as a subgroup of $N$. -/
instance BNPair.T_normal_in_N : (bp.T.subgroupOf bp.N).Normal := by
  have hker : bp.T.subgroupOf bp.N = bp.π.ker := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact (bp.π_ker ⟨x, hx⟩).symm
  rw [hker]
  exact MonoidHom.normal_ker bp.π


