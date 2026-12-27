module
public import Theorem.StatisticalMechanics.Code.FrontierA.LogNonnegativeSinusoid
public import Theorem.StatisticalMechanics.Code.FrontierA.TriangularIsingSymbol.Part2
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Theorem.StatisticalMechanics.Code.FrontierA.TriangularIsingGeneralSymbol
open MeasureTheory


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/TriangularIsingGeneralSymbol.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

@[expose]
def triangularIsingZ2Sign (e : Fin 2) : Real :=
  if e = 0 then 1 else -1

@[expose]
noncomputable def triangularIsingCornerMomentum (e : Fin 2) : Real :=
  e.val * Real.pi

@[expose]
def triangularIsingCornerFactor
    (e1 e2 : Fin 2) (t1 t2 t3 : Real) : Real :=
  let s1 := triangularIsingZ2Sign e1
  let s2 := triangularIsingZ2Sign e2
  1 - s1 * t1 - s2 * t2 - s1 * s2 * t3 -
    s1 * s2 * t1 * t2 - s2 * t1 * t3 - s1 * t2 * t3 +
    t1 * t2 * t3

end StatMech.FrontierA
