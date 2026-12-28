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
@[expose] public section


namespace AlgebraicGeometry.CompletenessValuationCriterion

universe u
structure DominantProjectionData {k : Type u} [Field k]
    (X : AlgVariety k) (Y : Type u) [TopologicalSpace Y]
    (V : Set (X.carrier × Y)) where
  Z : SubvarietyOf X
  Vvar : AlgVariety k
  embed : Vvar.carrier → X.carrier × Y
  embed_mem : ∀ p, embed p ∈ V
  toZ : Vvar.carrier → Z.toVariety.carrier
  psiStar : Z.toVariety.functionField →+* Vvar.functionField
  psiStar_inj : Function.Injective psiStar
  psiStar_base_compat : ∀ x : k,
    psiStar (Z.toVariety.baseEmbed x) = Vvar.baseEmbed x

end AlgebraicGeometry.CompletenessValuationCriterion
