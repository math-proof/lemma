module
import all Def.StatisticalMechanics.Code.Universality.HexStripBandClose.Part2
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Universality.HexStripWindingClose.Part5
public import Theorem.StatisticalMechanics.Code.Universality.HexInfraDisplacement.Part4
public import Theorem.StatisticalMechanics.Code.Universality.HexFiniteStripEnum.Part6
public import Def.StatisticalMechanics.Code.Universality.HexStripBandClose.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexStripBandClose.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open HexWalk List Complex

open scoped BigOperators Real


@[simp] theorem hexJordan_toStripBand_H (inRegion : ℂ → Prop) (a : ℂ) (h0 : ℤ) (z : ℂ)
    (B : HexStripSimplyConnected inRegion a h0 z) :
    (hexJordan_toStripBand inRegion a h0 z B).H = B.H := by rfl

@[simp] theorem hexJordan_toStripBand_w (inRegion : ℂ → Prop) (a : ℂ) (h0 : ℤ) (z : ℂ)
    (B : HexStripSimplyConnected inRegion a h0 z) :
    (hexJordan_toStripBand inRegion a h0 z B).w = B.w := by rfl


end StatMech.Universality
