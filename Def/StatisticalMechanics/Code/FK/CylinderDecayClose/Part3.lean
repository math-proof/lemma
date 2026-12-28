module
public import Theorem.StatisticalMechanics.Code.FK.IntegralDecayClose.Part5
public import Theorem.StatisticalMechanics.Code.FK.FiniteVolumeShift.Part5
public import Theorem.StatisticalMechanics.Code.FK.CylinderDecayClose.Part3
open MeasureTheory Filter Topology BoundedContinuousFunction SimpleGraph Set
open StatMech.ConfigSpace StatMech.Lattice
open scoped BigOperators


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/CylinderDecayClose.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

open StatMech.IsingFK

variable {d : ℕ}


variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]


def cdc_boxMultiOpenEvent (N : ℕ) (t : Finset (Sym2 (boxVerts d N))) :
    Set (ConfigSpace (Sym2 (boxVerts d N))) :=
  {σ | ∀ eb ∈ t, σ eb = true}


end FK
end StatMech
