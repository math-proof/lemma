module
import all Abbrev.StatisticalMechanics.Code.FK.InfiniteVolume
import all Def.StatisticalMechanics.Code.FK.FreeWeakLimit.Part2
import all Def.StatisticalMechanics.Code.FK.FreeWeakLimit.Part3
import all Def.StatisticalMechanics.Code.FK.InducedBC.Part2
public import Mathlib
public import Theorem.StatisticalMechanics.Code.FK.InducedBC.Part11
public import Theorem.StatisticalMechanics.Code.FK.WiredDomChain.Part4
public import Theorem.StatisticalMechanics.Code.FK.Limits
public import Theorem.StatisticalMechanics.Code.FK.InfiniteVolume.Part7
public import Theorem.StatisticalMechanics.Code.Foundations.MonotoneLimit
public import Theorem.StatisticalMechanics.Code.Foundations.WeakConvergence
public import Def.StatisticalMechanics.Code.FK.FreeWeakLimit.Part3
open MeasureTheory Filter Topology SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/FreeWeakLimit.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

open StatMech.Lattice StatMech.IsingFK

variable {d : ℕ}


@[simp] theorem isOutsideOnlyFree_mk (d n : ℕ) (ψ : ConfigSpace (Sym2 (boxVerts d (n+1))))
    (v : boxVerts d (n+1)) :
    IsOutsideOnlyFree d n ψ ((outsideOpenGraph d n ψ).connectedComponentMk v)
      ↔ OutsideOnlyFree d n ψ v :=
  Iff.rfl


end FK
end StatMech
