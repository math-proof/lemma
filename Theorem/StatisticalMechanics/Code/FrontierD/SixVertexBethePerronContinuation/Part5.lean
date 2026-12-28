module
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBethePerronContinuation
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBethePerronContinuation.Part3
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBethePerronContinuation.Part4
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBethePerronContinuation.Part5
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexBetheZeroPhaseSingle.Part3
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Instance.StatisticalMechanics.Code.FrontierD.SixVertexBethePerronContinuation.Part2
open Finset Filter Matrix Topology


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexBethePerronContinuation.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

noncomputable section

theorem sixVertexNoAdjacentInfinityGraph_adjMatrix :
    (sixVertexNoAdjacentInfinityGraph N n).adjMatrix Real =
      sixVertexNoAdjacentTransferInfinity N n := by
  classical
  ext x y
  rw [SimpleGraph.adjMatrix_apply]
  simp [sixVertexNoAdjacentInfinityGraph, SimpleGraph.induce, SimpleGraph.comap,
    sixVertexInfinityGraph, sixVertexNoAdjacentTransferInfinity, sixVertexSectorTransferInfinity]
  congr 1

end
end StatMech.FrontierD
