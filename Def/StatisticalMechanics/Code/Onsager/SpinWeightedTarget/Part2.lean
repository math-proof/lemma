module
public import Theorem.StatisticalMechanics.Code.Onsager.KWWeightedBounds
public import Theorem.StatisticalMechanics.Code.Onsager.KWMultiaffineBounded
public import Theorem.StatisticalMechanics.Code.Onsager.SpinCoefficientTarget.Part2
public import Theorem.StatisticalMechanics.Code.Onsager.SpinWeightedTarget


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Onsager/SpinWeightedTarget.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Onsager

open Matrix BigOperators StatMech.Ising

def ons_weightedRootIdentity (L : ℕ) [Fact (2 < L)] : Prop :=
  ∀ (a b : Fin 2)
    (weight : Sym2 (ZMod L × ZMod L) → ℂ) (q : ℝ),
    0 ≤ q →
    (∀ edge, ‖weight edge‖ ≤ q) →
    q < (2 * (Fintype.card (ons_Dart L) : ℝ) ^ 2)⁻¹ →
    ons_detWalkRoot
        (ons_KWmatWeightedPhase L weight ons_turnRoot
          (ons_spinPhase L a) (ons_spinPhase L b)) =
      ons_weightedSpinCharacterSum L weight a b

end StatMech.Onsager
