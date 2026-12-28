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
public import Structure.PrincipalSeriesBimodule.Function𝔥.Function𝔥.Type.AddCommGroup.Module.LieRingModule.LieModule.IsVermaModule.Type.AddCommGroup.Module.LieRingModule.LieModule.IsVermaModule


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/PrincipalSeries.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

universe u_mod

variable (R : Type*) [CommRing R]

variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]

variable {R 𝔤}

attribute [instance] PrincipalSeriesBimodule.M_source_acg
  PrincipalSeriesBimodule.M_source_mod PrincipalSeriesBimodule.M_source_lrm
  PrincipalSeriesBimodule.M_source_lm PrincipalSeriesBimodule.M_target_acg
  PrincipalSeriesBimodule.M_target_mod PrincipalSeriesBimodule.M_target_lrm
  PrincipalSeriesBimodule.M_target_lm

def PrincipalSeriesBimodule.carrierType
    {Δ : TriangularDecomposition R 𝔤}
    (P : PrincipalSeriesBimodule Δ) : Type _ :=
  { f : P.M_source →ₗ[R] Module.Dual R P.M_target //
    IsLocallyFiniteMap R f ∧
    ∀ m : P.M_source, IsInRestrictedDual R (f m) }

end
