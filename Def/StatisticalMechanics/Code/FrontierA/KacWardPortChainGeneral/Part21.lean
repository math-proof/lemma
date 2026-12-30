module
import all Def.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part11
import all Def.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part20
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardAcyclicElimination.Part3
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardStraightLineEmbedding.Part2
public import Mathlib.Data.Finset.Sort
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part20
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


noncomputable def kwOrderedIncreasingInternalDartFrom
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : KWPortOrder G)
    (p : KWDartPort G)
    (h : kwOrderedPortRank order p + 1 <
      Fintype.card (KWOutgoingDart (G := G) p.1)) :
    KWOrderedInternalSplitDart G order :=
  (kwOrderedInternalSplitDartEquiv G order).symm ⟨
    (p, kwOrderedPortAtRank order p.1
      ⟨kwOrderedPortRank order p + 1, h⟩), by
      exact ⟨rfl, Or.inl (by simp)⟩⟩

end StatMech.FrontierA
