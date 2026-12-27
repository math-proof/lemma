module


/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/FlagsParabolics.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Group
public import Instance.v1.Atlas.Buildings.code.GeometricAlgebra.FlagsParabolics
public import Class.GeometricAlgebra.CompleteFlagPairEquivalenceProperty.Type.Field.Type.AddCommGroup.Module
public import Class.GeometricAlgebra.OppositeSystemsConjugacyProperty.Type.Field.Type.AddCommGroup.Module
public section


namespace GeometricAlgebra

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- Two flags of the same type are linearly equivalent: there exists a linear
automorphism of `V` mapping one to the other levelwise. -/
class FlagEquivalenceProperty (k : Type*) [Field k]
    (V : Type*) [AddCommGroup V] [Module k V] : Prop where
  equiv_linear : ∀ F₁ F₂ : Flag k V, F₁.sameType F₂ →
    ∃ (e : V ≃ₗ[k] V) (hlen : F₁.len = F₂.len),
      ∀ i : Fin F₁.len, (F₁.spaces i).map e.toLinearMap = F₂.spaces (i.cast hlen)

end GeometricAlgebra
