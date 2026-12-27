module
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheEquations.Part5
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheVariational.Part4
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexBetheEquations.Part7
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheVariational.Part4
open Finset Filter Topology


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexBetheVariational.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

noncomputable section

theorem sixVertexBetheResidual_eq_zero_iff
    (c : ℝ) (N n : ℕ) (p : Fin n → ℝ) :
    (∀ j, sixVertexBetheResidual c N n p j = 0) ↔
      SixVertexSatisfiesBetheEquations c N n p := by
  constructor <;> intro h j
  · have hj := h j
    unfold sixVertexBetheResidual at hj
    linarith
  · unfold sixVertexBetheResidual
    linarith [h j]


end
end StatMech.FrontierD
