module
public import Mathlib.Combinatorics.Graph.Basic
public import Theorem.StatisticalMechanics.Code.Lattice.JordanEnclosureDuality.Part4
public import Theorem.StatisticalMechanics.Code.Lattice.PeierlsHoleFreeBoundary.Part4
public import Theorem.StatisticalMechanics.Code.Ising.KramersWannierClose.Part2
public import Theorem.StatisticalMechanics.Code.Walls.fwrfaceregion.Part3
public import Theorem.StatisticalMechanics.Code.Ising.KWGeometricDual.Part7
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


noncomputable def kwg_cutSet {V E : Type*} [Finite E]
    (ends : E → Sym2 V) (c : V → Bool) : Finset E := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  exact Finset.univ.filter (fun e => kwg_isSplit c (ends e))

end Ising
end StatMech
