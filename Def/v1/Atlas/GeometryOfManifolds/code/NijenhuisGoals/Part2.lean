/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/NijenhuisGoals.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Def.v1.Atlas.GeometryOfManifolds.code.NijenhuisGoals
public import Structure.Form01OnMfd.All_FunctionTangentSpace.All_FunctionTangentSpace.All_Eq
public import Structure.CartanDataOnMfd.FunctionAll_Function_RealFunction_FunctionAll_TangentSpace.Function_FunctionFunctionS_Real.All_Eq_SubSubLieDS_Fun.All_EqLieD_Fun_Sub.All_EqLieD_Fun_Neg.All_Eq_Neg.FunctionForm01OnMfdJstrAll_FunctionTangentSpace.All_Eq_AddAddSub

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open DifferentialFormSpace


/-- Evaluation of the dual Nijenhuis map $N^*\alpha(U, V) = \alpha(N_J(U, V))$ — pair the
$(0,1)$-form's real part with the Nijenhuis tensor. -/
noncomputable def nijDualEvalOnMfd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (Jstr : ACSOnMfd I M)
    (f : Form01OnMfd Jstr) (U V : ∀ x : M, TangentSpace I x) (x : M) : ℝ :=
  (f.re x) (nijenhuisTensorMfd Jstr U V x)

