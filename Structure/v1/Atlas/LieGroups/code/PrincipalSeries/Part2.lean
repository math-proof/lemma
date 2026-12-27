/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/PrincipalSeries.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.LieGroups.code.VermaModules.Part7
public import Lemma.Int.WeightSubspace.eq.ToSubmoduleWeightSpace
public import Theorem.Int.IsInQPlus0
public import Def.v1.Atlas.LieGroups.code.CategoryO.Part3
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Abbrev.v1.Atlas.LieGroups.code.PrincipalSeries


public noncomputable section

universe u_mod

variable (R : Type*) [CommRing R]

variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]

variable {R 𝔤}

structure PrincipalSeriesBimodule
    (Δ : TriangularDecomposition R 𝔤) where
  wt_lambda : Δ.𝔥 →ₗ[R] R
  wt_mu : Δ.𝔥 →ₗ[R] R
  M_source : Type u_mod
  [M_source_acg : AddCommGroup M_source]
  [M_source_mod : Module R M_source]
  [M_source_lrm : LieRingModule 𝔤 M_source]
  [M_source_lm : LieModule R 𝔤 M_source]
  verma_source : TriangularDecomposition.IsVermaModule Δ M_source wt_lambda
  M_target : Type u_mod
  [M_target_acg : AddCommGroup M_target]
  [M_target_mod : Module R M_target]
  [M_target_lrm : LieRingModule 𝔤 M_target]
  [M_target_lm : LieModule R 𝔤 M_target]
  verma_target : TriangularDecomposition.IsVermaModule Δ M_target wt_mu

end
