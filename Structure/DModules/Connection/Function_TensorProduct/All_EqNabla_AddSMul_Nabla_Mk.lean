/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/DModules.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Def.v1.Atlas.LieGroups.code.DModules.Part2
public import Structure.DModules.LeftDModuleSheaf.FunctionI_Type.All_AddCommGroupSections.All_Module_Sections_ToSemiring_ToAddCommMonoidInstAddCommGroup.All_Function_FunctionSectionsS.All_EqRestrict_Let.All_EqRestrict_Let.All_EqRestrictInclRefl.All_EqRestrictS.All_FunctionSemicolonAll_EqRestrict.All_Imp_Any_All_EqRestrict.All_Any_Eq_Let.All_Let
public import Structure.DModules.RightDModuleSheaf.FunctionI_Type.All_AddCommGroupSections.All_Let.All_Function_FunctionSectionsS.All_EqRestrict_Let.All_EqRestrict_Let.All_EqRestrictInclRefl.All_EqRestrictS.All_FunctionSemicolonAll_EqRestrict.All_Imp_Any_All_EqRestrict.All_Any_Eq_Let
@[expose] public section


namespace DModules

universe u v w
open scoped TensorProduct
structure Connection (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
    (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] where
  nabla : M →ₗ[k] (TensorProduct A M (KaehlerDifferential k A))
  leibniz : ∀ (f : A) (m : M), nabla (f • m) =
    f • nabla m + TensorProduct.mk A M (KaehlerDifferential k A) m (KaehlerDifferential.D k A f)

end DModules
