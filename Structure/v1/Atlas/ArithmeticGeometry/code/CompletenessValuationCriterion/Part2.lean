/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/CompletenessValuationCriterion.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Instance.v1.Atlas.ArithmeticGeometry.code.CompleteVarieties
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.CompleteVarieties
public import Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.ValuationRings
public import Def.v1.Atlas.ArithmeticGeometry.code.ValuationRings.Part4
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.NoetherianSpace
public import Def.v1.Atlas.ArithmeticGeometry.code.CompletenessValuationCriterion
public import Structure.AlgebraicGeometry.CompletenessValuationCriterion.DominantProjectionData.SubvarietyOf.AlgVariety.FunctionCarrierProdCarrier.All_InEmbed.FunctionCarrierS.FunctionFunctionFieldS.InjectivePsiStar.All_EqPsiStarBaseEmbedToVariety
public import Structure.AlgebraicGeometry.CompletenessValuationCriterion.CoordRingEvalData.SubringFunctionFieldVvarDpd.FunctionCoordRingY.All_InBaseEmbedVvarDpd_CoordRingY.All_EqEvalAtQ.All_EqPsiStar_BaseEmbedToVarietyZDpd_BaseEmbedVvar
public section

universe u


namespace AlgebraicGeometry.CompletenessValuationCriterion

attribute [instance] AlgVariety.topInst AlgVariety.ffField

end AlgebraicGeometry.CompletenessValuationCriterion
