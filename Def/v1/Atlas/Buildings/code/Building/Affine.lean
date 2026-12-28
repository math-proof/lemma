/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Building/Affine.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Structure.v1.Atlas.Buildings.code.Building.Basic.Part2
public import Structure.v1.Atlas.Buildings.code.Building.ApartmentsCoxeter
public import Mathlib.GroupTheory.Coxeter.Length
public import Def.v1.Atlas.Buildings.code.BNPair.Basic
public import Structure.BNPairAxioms.All_Imp_SubsetSetMulBruhatCellSBp_BruhatCell_Mul_SimpleToCoxeterSystem.All_Imp_SubsetSetMulBruhatCellSBp_UnionBruhatCellS.All_ImpEqU3A0Bp_SimpleToCoxeterSystem
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

set_option linter.unusedSectionVars false

open ChamberComplex


namespace CoxeterMatrix

variable {B : Type*}

/-- A Coxeter matrix is indecomposable if its Coxeter graph (with edges
$\{s,t\}$ whenever $M_{st} \ne 2$) is connected: any partition of the
generating set into two nonempty subsets is joined by a non-commuting
generator pair. -/
def IsIndecomposable (M : CoxeterMatrix B) : Prop :=
  ∀ (S₁ S₂ : Set B),
    (∀ b, b ∈ S₁ ∨ b ∈ S₂) →
    (∀ b, ¬(b ∈ S₁ ∧ b ∈ S₂)) →
    S₁.Nonempty →
    S₂.Nonempty →
    ∃ s₁ ∈ S₁, ∃ s₂ ∈ S₂, M.M s₁ s₂ ≠ 2

/-- The cosine matrix $C$ of a Coxeter matrix $M$:
$C_{ij} = -\cos(\pi / M_{ij})$. This is the matrix of the standard symmetric
bilinear form used to test sphericity/affineness of $M$. -/
noncomputable def cosineMatrix (M : CoxeterMatrix B) : Matrix B B ℝ :=
  fun i j => -Real.cos (Real.pi / (M.M i j : ℝ))

/-- A Coxeter matrix $M$ is affine if its cosine matrix is positive semidefinite
but not positive definite. This characterises the affine Coxeter types
$\tilde A_n, \tilde B_n, \tilde C_n, \tilde D_n$, etc. -/
noncomputable def IsAffine (M : CoxeterMatrix B) : Prop :=
  M.cosineMatrix.PosSemidef ∧ ¬M.cosineMatrix.PosDef

end CoxeterMatrix

variable {V : Type*} [DecidableEq V]

namespace Building

/-- A building is affine if it has a Coxeter type whose Coxeter matrix is
indecomposable and affine. -/
def IsAffineBuilding (b : Building V) : Prop :=
  ∃ (ct : CoxeterTypeOfBuilding b),
    ct.matrix.IsIndecomposable ∧ ct.matrix.IsAffine

/-- A building is a tree if it is an affine building of rank one (a single
generator), i.e. type $\tilde A_1$. -/
def IsTree (b : Building V) : Prop :=
  ∃ (ct : CoxeterTypeOfBuilding b),
    ct.matrix.IsIndecomposable ∧ ct.matrix.IsAffine ∧
    Nonempty (ct.B_idx ≃ Fin 1)

end Building
