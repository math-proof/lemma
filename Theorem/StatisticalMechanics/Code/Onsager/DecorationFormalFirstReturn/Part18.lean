module
import all Abbrev.Onsager.Type.Nat.Ons_Dart.Nat
import all Def.StatisticalMechanics.Code.Onsager.DecorationFormalFirstReturn.Part11
import all Def.StatisticalMechanics.Code.Onsager.DecorationFormalFirstReturn.Part19
public import Theorem.StatisticalMechanics.Code.Onsager.DecorationFormalExternal.Part3
public import Def.StatisticalMechanics.Code.Onsager.DecorationFormalFirstReturn.Part19


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Onsager/DecorationFormalFirstReturn.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Onsager

open BigOperators Finset

@[simp] theorem ons_decForgetBoundedRoot_exponent
    {L N : ℕ} {d : ons_Dart L}
    (root : ons_DecRootedAtomBounded L d N) :
    ons_decRootedAtomExponent (ons_decForgetBoundedRoot root) =
      ons_decBoundedRootExponent root := by
  unfold ons_decBoundedRootExponent
  rfl

@[simp] theorem ons_decForgetBoundedRoot_weight
    (L : ℕ) [Fact (2 < L)] (a b : Fin 2) {N : ℕ} {d : ons_Dart L}
    (root : ons_DecRootedAtomBounded L d N) :
    ons_decRootedAtomWeight L a b (ons_decForgetBoundedRoot root) =
      ons_decBoundedRootWeight L a b root := by
  unfold ons_decBoundedRootWeight
  rfl

end StatMech.Onsager
