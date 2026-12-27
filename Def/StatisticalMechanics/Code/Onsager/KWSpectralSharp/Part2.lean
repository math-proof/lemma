module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Theorem.StatisticalMechanics.Code.Onsager.KWSpectral.Part2
public import Theorem.StatisticalMechanics.Code.Onsager.TurningTelescope.Part3
public import Theorem.StatisticalMechanics.Code.Onsager.KWSpectralSharp


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Onsager/KWSpectralSharp.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Onsager

open Matrix BigOperators

open scoped Matrix.Norms.L2Operator


@[expose]
noncomputable def ons_arrivalTurnMatrix (L : ℕ) :
    Matrix (ons_Dart L) (ons_Dart L) ℂ :=
  fun d2 d1 => if d2.1 = d1.1 then ons_turnMatrix ons_turnRoot d2.2 d1.2 else 0

end StatMech.Onsager
