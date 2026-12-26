module
public import Def.StatisticalMechanics.Code.Lattice.Clusters.Part7
public import Theorem.StatisticalMechanics.Code.Foundations.ProductMeasure.Part2
open MeasureTheory
open scoped NNReal


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Percolation/Theta.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Percolation

open StatMech.Lattice


def origin (d : ℕ) : Site d := fun _ => 0


def percolationEvent (d : ℕ) : Set (ConfigSpace (Sym2 (Site d))) :=
  {ω | (StatMech.Lattice.cluster d ω (origin d)).Infinite}


noncomputable def theta (d : ℕ) (p : NNReal) (hp : p ≤ 1) : ℝ :=
  (bernoulliProductMeasure (E := Sym2 (Site d)) p hp).real (percolationEvent d)


def subcriticalSet (d : ℕ) : Set NNReal :=
  {p : NNReal | ∃ hp : p ≤ 1, theta d p hp = 0}


noncomputable def pc (d : ℕ) : NNReal :=
  sSup (subcriticalSet d)

end Percolation
end StatMech
