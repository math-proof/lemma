module
public import Theorem.StatisticalMechanics.Code.Sharpness.CToOne.Part3
public import Theorem.StatisticalMechanics.Code.Ising.FiniteVolumeDomain
public import Instance.Fintype.Sharpness.Brace
public import Instance.DecidableRel.AdjSctTranslatedBoxGraph
open Filter Topology


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Sharpness/CToOneLattice.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Sharpness

open Ising Lattice


def sctTranslatedInDouble (d n : ℕ) (y : sctBox d n) (z : sctBox d (2 * n)) : Prop :=
  z.1 ∈ sctTranslatedBox d n y.1

end Sharpness
end StatMech
