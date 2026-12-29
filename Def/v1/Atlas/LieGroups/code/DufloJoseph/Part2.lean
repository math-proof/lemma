module
public import Instance.v1.Atlas.LieGroups.code.MaximalQuotients
public import Theorem.Int.Any_EqUeaAction
public import Lemma.Fin.Any_Eq.Ne_0
public import Lemma.Complex.Any_AndSurjective_All_EqSurjAdjointActionTensorBimoduleTrivial.et.All_FiniteComplexHomAdEquivariant.IsHarishChandraBimodule.IsIrreducible
public import Def.v1.Atlas.LieGroups.code.HighestWeightModules.Part2
public import Theorem.v1.Atlas.LieGroups.code.HarishChandraCorollaries
public import Theorem.v1.Atlas.LieGroups.code.DufloJoseph


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/DufloJoseph.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

variable {R : Type*} [CommRing R]

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]

attribute [local instance 100] LieRing.ofAssociativeRing in
def ueaIotaRange : Submodule R (UniversalEnvelopingAlgebra R 𝔤) :=
  LinearMap.range (UniversalEnvelopingAlgebra.ι R : 𝔤 →ₗ⁅R⁆ UniversalEnvelopingAlgebra R 𝔤).toLinearMap

def ueaScalarsSubmodule : Submodule R (UniversalEnvelopingAlgebra R 𝔤) :=
  LinearMap.range (Algebra.linearMap R (UniversalEnvelopingAlgebra R 𝔤))

end
