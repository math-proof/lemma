/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BeilinsonBernstein.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Def.v1.Atlas.LieGroups.code.BeilinsonBernstein.Part2
public import Structure.BeilinsonBernstein.BBDataZero.Type.LieRingGLie.LieAlgebraComplexGLie.IsSemisimpleComplexGLie.SmoothAlgVariety.CAlgebra.CAlgebra.FunctionUniversalEnvelopingAlgebraComplexGLie_InstLieRingInstLieAlgebraCarrier.FunctionUniversalEnvelopingAlgebraComplexGLie_InstLieRingInstLieAlgebraCarrier.SurjectiveProj₀.All_ImpEqS_0.Type.Type.GradedAlgebra.GradedAlgebra.GradedAlgebra.FunctionCarrierS.FunctionCarrierS.FunctionCarrierS.Bijective.FunctionCarrierS.LeftInverseSymbol_projIncl_TstarF.SetCarrierGrU₀.EqAdjoinComplexGenerators_grU₀.SetCarrierGrU₀.SubsetGenerators_grU₀UnionRangeAlgebraMapComplexCarrierGrU₀Generators_grU₀_deg1.FunctionCarrierS.All_EqGr_a₀_SymbolOfAction.All_Eq_SymbolOfAction.AbCat.AbCat.Obj_Obj.Obj_Obj.FunctionNatSubmoduleComplexCarrier.FunctionNatSubmoduleComplexCarrier.All_Any_In_Filtration_U₀.All_ImpLeS.All_Any_In_Filtration_DF.Function_FunctionBrace_CarrierGrU₀.Function_FunctionBrace_CarrierGrDF.All_IffEq_0In_FiltPredFiltration_U₀.All_IffEq_0In_FiltPredFiltration_DF.All_Eq_SubQuotient_DFS.All_ImpLeS.All_Eq_AddQuotient_U₀S.All_Eq_SubQuotient_U₀S.All_Eq_AddQuotient_DFS.All_Any_EqQuotient_DF.All_Any_EqQuotient_U₀.FunctionNatSubmoduleComplexUniversalEnvelopingAlgebra_GLie_InstLieRingInstLieAlgebra.All_ImpInS.All_ImpIn_Filtration_U₀_Any_AndIn_Filtration_UEA_EqProj₀.All_EqGr_a₀_Quotient_DF.RightInverseSymbol_projIncl_TstarF.All_Any_EqQuotient_DFS

@[expose] public section

open CategoryTheory


namespace BeilinsonBernstein

noncomputable section

universe u

attribute [instance] CAlgebra.instRing CAlgebra.instAlgebra

attribute [instance] AbCat.instCat

attribute [instance] GradedAlgebra.instRing GradedAlgebra.instAlgebra

attribute [instance] BBDataZero.instLieRing BBDataZero.instLieAlgebra BBDataZero.instSemisimple

noncomputable def BBDataZero.a₀ (D : BBDataZero) : D.U₀.carrier →ₐ[ℂ] D.DF.carrier :=
  AlgHom.liftOfSurjectiveNC D.proj₀ D.proj₀_surjective D.actionMap D.ker_inclusion

end
end BeilinsonBernstein
