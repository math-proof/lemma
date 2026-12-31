module
import all Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaCollisionResummation.Part5
import all Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaCollisionResummation.Part6
import all Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaCurrentGraph.Part2
import all Def.StatisticalMechanics.Code.Sharpness.FluxEdgeCopyBridge.Part2
public import Theorem.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaComponentReflection.Part2
public import Theorem.StatisticalMechanics.Code.Sharpness.BackbonePartialEdgeCopySwitching.Part6
public import Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaCollisionResummation.Part6
open Finset


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Ising/LebowitzPfisterReplicaCollisionResummation.lean -/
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

@[simp] theorem lpReplicaCollisionCopyEquiv_edge
    (G : SimpleGraph V) (sites : I -> V)
    (a b : (lpReplicaCurrentGraph G sites).edgeFinset -> Nat)
    (c : LPReplicaCollisionCopy G sites a b) :
    (lpReplicaCollisionCopyEquiv G sites a b c).1 = c.1 := by rfl

theorem lpReplicaCollisionCopyEquiv_ends
    (G : SimpleGraph V) (sites : I -> V)
    (a b : (lpReplicaCurrentGraph G sites).edgeFinset -> Nat)
    (c : LPReplicaCollisionCopy G sites a b) :
    StatMech.Sharpness.FluxEdgeCopy.endsM
        (lpReplicaCurrentGraph G sites)
        (lpReplicaCollisionProfile G sites a b)
        (lpReplicaCollisionCopyEquiv G sites a b c) = c.1.1 := by
  rfl


end
end StatMech.Ising
