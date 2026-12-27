module
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexFiniteTorus.Part5
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexFreeEnergy
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexWidthFreeEnergy.Part3
open Finset Matrix Filter Topology


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexWidthFreeEnergy.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

@[expose]
noncomputable def sixVertexWidthMaxSectorCount (N : ℕ) (c : ℝ) : ℝ :=
  ∑ n : Fin (N + 1),
    if sixVertexWidthSectorTopEigenvalue N c n = sixVertexWidthTopEigenvalue N c
    then 1 else 0

end StatMech.FrontierD
