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
@[expose] public section


namespace AlgebraicGeometry.CompletenessValuationCriterion

universe u
structure CoordRingEvalData {k : Type u} [Field k]
    {X : AlgVariety k} {Y : Type u} [TopologicalSpace Y]
    {V : Set (X.carrier × Y)}
    (dpd : DominantProjectionData X Y V) (Q : Y) where
  coordRingY : Subring dpd.Vvar.functionField
  evalAtQ : coordRingY →+* k
  base_le_coordRingY : ∀ x : k, dpd.Vvar.baseEmbed x ∈ coordRingY
  evalAtQ_fixes_base : ∀ (x : k) (hx : dpd.Vvar.baseEmbed x ∈ coordRingY),
    evalAtQ ⟨dpd.Vvar.baseEmbed x, hx⟩ = x
  psiStar_base_compat : ∀ x : k,
    dpd.psiStar (dpd.Z.toVariety.baseEmbed x) = dpd.Vvar.baseEmbed x

end AlgebraicGeometry.CompletenessValuationCriterion
