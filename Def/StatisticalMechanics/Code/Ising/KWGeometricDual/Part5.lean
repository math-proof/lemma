module
public import Mathlib.Combinatorics.Graph.Basic
public import Theorem.StatisticalMechanics.Code.Lattice.JordanEnclosureDuality.Part4
public import Theorem.StatisticalMechanics.Code.Lattice.PeierlsHoleFreeBoundary.Part4
public import Theorem.StatisticalMechanics.Code.Ising.KramersWannierClose.Part2
public import Theorem.StatisticalMechanics.Code.Walls.fwrfaceregion.Part3
public import Theorem.StatisticalMechanics.Code.Ising.KWGeometricDual.Part4
open scoped BigOperators
open Finset SimpleGraph Set


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Ising/KWGeometricDual.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Ising

open StatMech.Lattice

open StatMech.Walls


def kwg_isSplit {V : Type*} (c : V → Bool) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => c x ≠ c y, by
    intro x y
    apply propext
    exact ne_comm⟩

end Ising
end StatMech
