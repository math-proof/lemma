module
import all Def.StatisticalMechanics.Code.IsingFK.IsingBoxEncoding.Part3
import all Def.StatisticalMechanics.Code.FK.EsCorrelations
public import Mathlib
public import Theorem.StatisticalMechanics.Code.IsingFK.FvES.Part4
public import Theorem.StatisticalMechanics.Code.IsingFK.EsWired.Part11
public import Theorem.StatisticalMechanics.Code.IsingFK.EsInfinite.Part2
public import Theorem.StatisticalMechanics.Code.IsingFK.Q2.Part2
public import Theorem.StatisticalMechanics.Code.FK.EsCorrelations.Part4
public import Theorem.StatisticalMechanics.Code.FK.InfiniteVolume.Part7
public import Def.StatisticalMechanics.Code.Ising.Magnetization.Part3
public import Def.StatisticalMechanics.Code.IsingFK.IsingBoxEncoding.Part3
open MeasureTheory
open scoped BigOperators


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/IsingFK/IsingBoxEncoding.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace IsingFK

open StatMech.FK StatMech.Potts StatMech.Lattice StatMech.Ising StatMech.Percolation


section Lattice

variable {d : ℕ}


theorem isingSpin_bToF (b : Bool) : isingSpin (bToF b) = (if b then (1 : ℝ) else -1) := by
  unfold bToF isingSpin; cases b <;> simp


end Lattice
end IsingFK
end StatMech
