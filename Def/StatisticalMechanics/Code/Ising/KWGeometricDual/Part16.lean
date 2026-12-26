module
public import Mathlib.Combinatorics.Graph.Basic
public import Theorem.StatisticalMechanics.Code.Lattice.JordanEnclosureDuality.Part4
public import Theorem.StatisticalMechanics.Code.Lattice.PeierlsHoleFreeBoundary.Part4
public import Theorem.StatisticalMechanics.Code.Ising.KramersWannierClose.Part2
public import Theorem.StatisticalMechanics.Code.Walls.fwrfaceregion.Part3
public import Theorem.StatisticalMechanics.Code.Ising.KWGeometricDual.Part14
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


noncomputable def kwg_CutEvenMatching {Vp Vd E : Type*} [Fintype Vp] [Fintype Vd]
    [Fintype E] [DecidableEq Vp] [DecidableEq Vd] [DecidableEq E]
    (primalEnds : E → Sym2 Vp) (dualEnds : E → Sym2 Vd) (t mult : ℝ) : Prop := by
  classical
  exact (∑ c : Vp → Bool, t ^ (kwg_cutSet primalEnds c).card) =
    mult * ∑ F : Finset E, if kwg_IsEven dualEnds F then t ^ F.card else 0


end Ising
end StatMech
