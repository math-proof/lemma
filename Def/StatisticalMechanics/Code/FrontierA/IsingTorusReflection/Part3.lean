module
public import Theorem.StatisticalMechanics.Code.FrontierA.IsingTorusGaussianDomination.Part3
public import Theorem.StatisticalMechanics.Code.FrontierA.IsingTorusReflection.Part3
open Finset
open scoped BigOperators


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/IsingTorusReflection.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

open StatMech.Ising

variable {d k : Nat}

@[expose]
def isingTorusInLowerHalf (i : Fin d) (x : IsingDyadicTorus d k) : Prop :=
  (x i).val < 2 ^ (k + 1)

end StatMech.FrontierA
