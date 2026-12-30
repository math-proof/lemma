module
import all Def.StatisticalMechanics.Code.Universality.HexCyclicVertexPartition
import all Def.StatisticalMechanics.Code.Universality.HexVertexBijection
public import Theorem.StatisticalMechanics.Code.Universality.HexFiniteRegion.Part4
public import Theorem.StatisticalMechanics.Code.Universality.HexInfraWinding
public import Def.StatisticalMechanics.Code.Universality.HexCyclicVertexPartition


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexCyclicVertexPartition.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open Complex Function HexWalk

open scoped BigOperators

noncomputable section

variable {region : ℂ → Prop} {a : ℂ} {h0 : ℤ} {v du : ℂ}


@[simp] theorem hexCyclicSucc_pred (j : Fin 3) :
    hexCyclicSucc (hexCyclicPred j) = j := by
  fin_cases j <;> rfl

@[simp] theorem hexCyclicPred_succ (j : Fin 3) :
    hexCyclicPred (hexCyclicSucc j) = j := by
  fin_cases j <;> rfl


theorem hexCyclicSucc_mid (v du : ℂ) (j : Fin 3) :
    labelMid v du (hexCyclicSucc j) =
      v + hexOmega * (labelMid v du j - v) := by
  have hcube : hexOmega ^ 3 = 1 := hexOmega_primRoot.pow_eq_one
  fin_cases j
  · change v + hexOmega * du = v + hexOmega * (v + du - v)
    ring
  · change v + hexOmega ^ 2 * du = v + hexOmega * (v + hexOmega * du - v)
    ring
  · change v + du = v + hexOmega * (v + hexOmega ^ 2 * du - v)
    rw [add_sub_cancel_left, ← mul_assoc, ← pow_succ', hcube, one_mul]


theorem hexCyclicPred_mid (v du : ℂ) (j : Fin 3) :
    labelMid v du (hexCyclicPred j) =
      v + hexOmega ^ 2 * (labelMid v du j - v) := by
  have hcube : hexOmega ^ 3 = 1 := hexOmega_primRoot.pow_eq_one
  have h := hexCyclicSucc_mid v du (hexCyclicPred j)
  rw [hexCyclicSucc_pred] at h
  conv_rhs => rw [h, add_sub_cancel_left, ← mul_assoc, ← pow_succ, hcube, one_mul]
  abel


end
end StatMech.Universality
