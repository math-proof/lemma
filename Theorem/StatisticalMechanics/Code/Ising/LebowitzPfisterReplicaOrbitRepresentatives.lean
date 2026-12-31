module
import all Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaOrbitRepresentatives
public import Theorem.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaOrbitCardinality.Part2
public import Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaOrbitRepresentatives
open Finset


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Ising/LebowitzPfisterReplicaOrbitRepresentatives.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Ising

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

theorem lpReplicaCurrentEdgeRank_injective
    (G : SimpleGraph V) (sites : I -> V) :
    Function.Injective (lpReplicaCurrentEdgeRank G sites) :=
  (Fintype.equivFin _).injective


end
end StatMech.Ising
