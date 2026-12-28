module
import all Def.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part2
import all Def.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part4
import all Def.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part7
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardAcyclicElimination.Part3
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardStraightLineEmbedding.Part2
public import Mathlib.Data.Finset.Sort
public import Def.StatisticalMechanics.Code.FrontierA.KacWardPortChainGeneral.Part7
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


@[simp] theorem kwOrderedExternalSplitDartOfDart_fst
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : KWPortOrder G)
    (d : G.Dart) :
    (kwOrderedExternalSplitDartOfDart G order d).1.fst =
      kwPortOfDart G d := by
  rfl

@[simp] theorem kwOrderedExternalSplitDartOfDart_snd
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (order : KWPortOrder G)
    (d : G.Dart) :
    (kwOrderedExternalSplitDartOfDart G order d).1.snd =
      kwPortOfDart G d.symm := by
  rfl


end StatMech.FrontierA
