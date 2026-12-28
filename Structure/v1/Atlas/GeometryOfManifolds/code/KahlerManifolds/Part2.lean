/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/KahlerManifolds.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Structure.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds.Part4
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.AlmostComplexManifolds
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.ArnoldConjecture
public import Class.HasH1Injectivity.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.CompactLagrangian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds
public import Structure.IsIntegrableACS.All_EqNijenhuisTensorFieldJstr
public import Structure.IsCompatibleMfd.All_EqΩS.All_ImpNe_0GtΩ
public import Structure.KahlerStructure.SymplecticFormOnMfd.AlmostComplexStructure.IsIntegrableACS.IsCompatibleMfd
public import Structure.NijenhuisTensor.FunctionVFFunctionVFS.All_Eq_NegΙInst
public import Structure.IsNijenhuisOf.All_Eq_SubSub_ΙInstJ_BracketHbr_J.All_Eq_SubSub_ΙInstJ_J_BracketHbr_J
public import Structure.IsIntegrable.All_EqΙInstNNij
public import Structure.IsKahler.Any_AndIsNijenhuisOf.IsCompatibleACS
public import Structure.DolbeaultOps.All_Function.All_Function.All_EqDInst_AddDel_Delbar.All_EqDelDel_0.All_EqDelbarDelbar_0.All_EqDelbar_AddDelbarS.All_EqDelbar_SMul_Delbar
set_option autoImplicit false


public noncomputable section

open scoped Manifold


section MfdKahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

end MfdKahler


section DFSKahler

open DifferentialFormSpace

end DFSKahler
end
