module
import all Def.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part2
import all Def.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part4
import all Def.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part6
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardAcyclicElimination.Part3
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardStraightLineEmbedding.Part2
public import Mathlib.Data.Finset.Sort
public import Instance.DecidableEq.DartKwOrderedDartPortSplitGraph
public import Instance.DecidableRel.AdjKwOrderedDartPortSplitGraph
open scoped BigOperators


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/KacWardPortChainGeneral.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

open SimpleGraph Finset


@[simp] theorem kwOrderedDartPortSplitGraph_adj
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (order : KWPortOrder G) (p q : KWDartPort G) :
    (kwOrderedDartPortSplitGraph G order).Adj p q ↔
      kwDartOfPort G q = (kwDartOfPort G p).symm ∨
        (p.1 = q.1 ∧
          (kwOrderedPortRank order p + 1 = kwOrderedPortRank order q ∨
            kwOrderedPortRank order q + 1 = kwOrderedPortRank order p)) :=
  Iff.rfl


end StatMech.FrontierA
