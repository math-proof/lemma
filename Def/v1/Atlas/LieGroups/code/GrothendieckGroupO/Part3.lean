module
public import Def.v1.Atlas.LieGroups.code.ProjectiveFunctors.Part7
public import Theorem.Finset.EqMul_Mul.of.In_SimpleReflections
public import Def.v1.Atlas.LieGroups.code.HeckeKL.Part9
public import Def.v1.Atlas.LieGroups.code.CategoryOII
public import Structure.WeightBilinForm.FunctionFunctionS.All_EqFormS.All_Eq_AddFormS.All_EqFormSSubS.All_Le0Form.All_EqSMul2_MulCorootPairing.All_Le0CorootPairing_Sub.All_EqSMul2_Mul_Form.All_Lt0Form
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/GrothendieckGroupO.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open scoped TensorProduct

open ProjectiveFunctors Classical

universe u

variable {R : Type u} [CommRing R]

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra R 𝔤]

def WeightBilinForm.normSq {Δ : TriangularDecomposition R 𝔤} {wg : WeylGroupData Δ}
    (B : WeightBilinForm wg) (mu : Δ.𝔥 →ₗ[R] R) : R :=
  B.form mu mu

end
