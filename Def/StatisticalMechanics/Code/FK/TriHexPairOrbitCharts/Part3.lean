module
public import Theorem.StatisticalMechanics.Code.FK.TriHexPeriodicCrossingGeometry
public import Theorem.StatisticalMechanics.Code.FK.TriHexPairOrbitCharts.Part2
open SimpleGraph


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/TriHexPairOrbitCharts.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FK.PeriodicPlanar

open Lattice


def triangularPairOrbitTo : Sym2 (Site 2) →
    Site 2 × TriangularPairShape :=
  Sym2.lift ⟨triangularPairNormal, triangularPairNormal_symm⟩

end StatMech.FK.PeriodicPlanar
