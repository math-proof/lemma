module
import all Def.StatisticalMechanics.Code.Universality.HexStripWinding.Part4
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Universality.HexInfraWinding
public import Theorem.StatisticalMechanics.Code.Universality.HexInfraHeading
public import Theorem.StatisticalMechanics.Code.Universality.HexW1Sides.Part3
public import Theorem.StatisticalMechanics.Code.Universality.HexW1ExitGeom.Part5
public import Theorem.StatisticalMechanics.Code.Universality.HexW1HeadingWindow.Part4
public import Theorem.StatisticalMechanics.Code.Universality.HexStripWinding.Part5


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexStripWinding.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open HexWalk List Complex

open scoped BigOperators Real


noncomputable def hexStripWinding_trivialWindingBound (a : ℂ) (h0 : ℤ) :
    HexWindingBound (fun m => m = a) a h0 a :=
  hexStripWinding_toWindingBound (fun m => m = a) a h0 a (hexStripWinding_trivial a h0)
    (by
      intro ts hadm
      have hnil : ts = [] := hexW1_singleton_admissible_nil a h0 ts hadm
      subst hnil
      simpa only [hexInfra_headAccum_nil, hexStripWinding_trivial] using hexInfra_trivial_lastVertex a h0)


end StatMech.Universality
