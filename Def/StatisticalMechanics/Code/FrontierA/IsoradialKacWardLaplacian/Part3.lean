module
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialCellularRibbonDuality.Part2
public import Instance.StatisticalMechanics.Code.FrontierA.IsoradialKacWardLaplacian.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/IsoradialKacWardLaplacian.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

open Matrix Finset

open scoped BigOperators

variable {V E D : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]


@[expose]
noncomputable def finiteCRSFWitnessNext (X : finiteCRSFWitness V) : V -> V :=
  fun v => if h : X.1 v = v then X.2 ⟨v, h⟩ else X.1.symm v

end StatMech.FrontierA
