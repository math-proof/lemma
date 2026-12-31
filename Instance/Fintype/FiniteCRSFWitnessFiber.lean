module
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialCellularRibbonDuality.Part2
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialKacWardLaplacian.Part3
public import Abbrev.FrontierA.Type.Function


public section
noncomputable section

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



noncomputable instance finiteCRSFWitnessFiberFintype (next : V -> V) :
    Fintype (finiteCRSFWitnessFiber next) :=
  Fintype.subtype
    (Finset.univ.filter fun X : finiteCRSFWitness V =>
      finiteCRSFWitnessNext X = next) (by simp)

end StatMech.FrontierA
