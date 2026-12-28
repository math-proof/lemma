/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/Corollary30_20.lean -/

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
public import Def.v1.Atlas.LieGroups.code.BeilinsonBernstein.Part3
public import Structure.BeilinsonBernstein.PartialFlagData.Type.LieRingGLie.LieAlgebraComplexGLie.IsSemisimpleComplexGLie.SmoothAlgVariety.CAlgebra.AbCat.AbCat.Obj_Obj.Obj_Obj
public import Structure.BeilinsonBernstein.TwistedDiffOps.WeightSpace.CAlgebra
public import Structure.BeilinsonBernstein.TwistedDModuleCat.WeightSpace.AbCat
public import Structure.BeilinsonBernstein.BBDataTwisted.Type.LieRingGLie.LieAlgebraComplexGLie.IsSemisimpleComplexGLie.Type.FunctionWeightSpaceProp.SmoothAlgVariety.FunctionWeightSpaceCAlgebra.FunctionWeightSpaceCAlgebra.Function_FunctionUniversalEnvelopingAlgebraComplexGLie_InstLieRingInstLieAlgebraCarrierUOfWeightMu.Function_FunctionUniversalEnvelopingAlgebraComplexGLie_InstLieRingInstLieAlgebraCarrierDOfWeightMu.FunctionMuFunctionCarrierS.Type.Type.FunctionWeightSpaceGradedAlgebra.FunctionWeightSpaceGradedAlgebra.GradedAlgebra.FunctionMuFunctionCarrierS.FunctionMuFunctionCarrierS.FunctionMuFunctionCarrierS.All_Bijective.FunctionMuFunctionCarrierS.All_LeftInverseSymbol_projOfWeight_Incl_TstarFOfWeight.Function_SetCarrierGrUOfWeightMu.All_EqAdjoinComplexGenerators_grUOfWeight.Function_SetCarrierGrUOfWeightMu.All_SubsetGenerators_grUOfWeight_UnionRangeAlgebraMapComplexCarrierGrUOfWeight_Generators_grUOfWeight_deg1.FunctionMuFunctionCarrierS.All_ImpIn_Generators_grUOfWeight_deg1_Eq_SymbolOfActionOfWeight.All_ImpIn_Generators_grUOfWeight_deg1_EqCompIncl_TstarFOfWeight.Function_FunctionNatSubmoduleComplexCarrierUOfWeightMu.Function_FunctionNatSubmoduleComplexCarrierDOfWeightMu.All_Any_In_Filtration_UOfWeight.All_ImpLeS.All_Any_In_Filtration_DOfWeight.FunctionWeightSpaceAbCat.FunctionWeightSpaceAbCat.Function_ObjDModOfWeightMu_ObjUModOfWeight.Function_ObjUModOfWeightMu_ObjDModOfWeight.All_ImpInS.Function_Function_FunctionBrace_CarrierGrUOfWeightMu.Function_Function_FunctionBrace_CarrierGrDOfWeightMu.All_IffEq_0In_FiltPredFiltration_UOfWeight.All_IffEq_0In_FiltPredFiltration_DOfWeight.All_EqGr_aOfWeight_Quotient_UOfWeight.All_Eq_SubQuotient_DOfWeightS.All_ImpLeS.All_Any_EqQuotient_DOfWeight.All_Any_EqQuotient_UOfWeight.All_EqAOfWeight_ProjOfWeight.All_SurjectiveActionMapOfWeight.All_Any_EqQuotient_DOfWeightS
public import Theorem.AlgHom.EqLiftOfSurjectiveNC.of.All_Eq_0.Surjective
open CategoryTheory


namespace BeilinsonBernstein

public noncomputable section

universe u

structure EquivariantBBData extends BBDataTwisted where
  AlgGroupK : Type u
  instGroupK : Group AlgGroupK
  KEquivDModOfWeight : (mu : WeightSpace) → AbCat.{u}
  GKModOfWeight : (mu : WeightSpace) → AbCat.{u}
  inclKEquivDMod : (mu : WeightSpace) →
    (KEquivDModOfWeight mu).Obj ⥤ (DModOfWeight mu).Obj
  inclGKMod : (mu : WeightSpace) →
    (GKModOfWeight mu).Obj ⥤ (UModOfWeight mu).Obj
  inclKEquivDMod_faithful : ∀ mu, (inclKEquivDMod mu).Faithful
  inclGKMod_faithful : ∀ mu, (inclGKMod mu).Faithful
  GammaKEquivOfWeight : (mu : WeightSpace) →
    (KEquivDModOfWeight mu).Obj ⥤ (GKModOfWeight mu).Obj
  LocKEquivOfWeight : (mu : WeightSpace) →
    (GKModOfWeight mu).Obj ⥤ (KEquivDModOfWeight mu).Obj
  gammaKEquiv_compat : ∀ mu,
    GammaKEquivOfWeight mu ⋙ inclGKMod mu = inclKEquivDMod mu ⋙ GammaOfWeight mu
  locKEquiv_compat : ∀ mu,
    LocKEquivOfWeight mu ⋙ inclKEquivDMod mu = inclGKMod mu ⋙ LocOfWeight mu

end
end BeilinsonBernstein
