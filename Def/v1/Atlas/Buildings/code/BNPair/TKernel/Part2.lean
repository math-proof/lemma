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
public import Instance.v1.Atlas.Buildings.code.BNPair.TKernel

@[expose] public section

set_option linter.unusedSectionVars false

variable {G : Type*} [Group G] {B_idx : Type*} {M : CoxeterMatrix B_idx}
variable (bp : BNPair G M)


/-- The induced homomorphism $N/T \to W$ obtained by descending $\pi : N \to W$ through
its kernel $T$. -/
noncomputable def BNPair.quotientToW :
    bp.N ⧸ (bp.T.subgroupOf bp.N) →* M.Group :=
  QuotientGroup.lift _ bp.π (by
    intro x hx
    simp [Subgroup.mem_subgroupOf] at hx
    exact (bp.π_ker x).mpr hx)

/-- **The isomorphism $N/T \cong W$.** Packages `quotientToW` and its bijectivity into a
group isomorphism, identifying the Weyl group $W$ of the Coxeter system with the
quotient $N/T$ of the BN-pair. -/
noncomputable def BNPair.quotientIso :
    bp.N ⧸ (bp.T.subgroupOf bp.N) ≃* M.Group :=
  (QuotientGroup.quotientMulEquivOfEq (by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact (bp.π_ker ⟨x, hx⟩).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective bp.π bp.π_surj)

