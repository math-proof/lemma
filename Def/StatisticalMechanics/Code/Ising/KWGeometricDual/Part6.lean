module
public import Mathlib.Combinatorics.Graph.Basic
public import Theorem.StatisticalMechanics.Code.Lattice.JordanEnclosureDuality.Part4
public import Theorem.StatisticalMechanics.Code.Lattice.PeierlsHoleFreeBoundary.Part4
public import Theorem.StatisticalMechanics.Code.Ising.KramersWannierClose.Part2
public import Theorem.StatisticalMechanics.Code.Walls.fwrfaceregion.Part3
public import Theorem.StatisticalMechanics.Code.Ising.KWGeometricDual.Part5
public import Instance.Decidable.Kwg_isSplit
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


def kwg_incidentMod2 {V : Type*} (v : V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => (x = v ∧ y ≠ v) ∨ (y = v ∧ x ≠ v), by
    intro x y
    apply propext
    constructor <;> rintro (h | h)
    · exact Or.inr ⟨h.1, h.2⟩
    · exact Or.inl ⟨h.1, h.2⟩
    · exact Or.inr ⟨h.1, h.2⟩
    · exact Or.inl ⟨h.1, h.2⟩⟩

end Ising
end StatMech
