module
import all Def.StatisticalMechanics.Code.FK.QuadrantPartition.Part2
public import Mathlib
public import Theorem.StatisticalMechanics.Code.FK.RandomCluster.Part6
public import Theorem.StatisticalMechanics.Code.FK.SuperMultiplicative.Part4
public import Theorem.StatisticalMechanics.Code.FK.FKInterfaceSubadd.Part2
public import Theorem.StatisticalMechanics.Code.FK.QuadrantPartition.Part9
public import Theorem.StatisticalMechanics.Code.FK.CenteredFreeEnergy.Part3
public import Theorem.StatisticalMechanics.Code.FK.BoxFeketePerVolume.Part2
public import Theorem.StatisticalMechanics.Code.FK.EdgeConfigZ.Part11
open scoped BigOperators
open SimpleGraph Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/EdgeConfigZ.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace FK

open StatMech.Lattice


section BoxNesting

variable {d : ℕ}


section VanHove

variable {d : ℕ}


noncomputable def ecz_restUnivIso (m n : ℕ) :
    qp_restG (boxGraph d n) (ecz_vanHoveTag m n) Finset.univ ≃g boxGraph d n where
  toEquiv := Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ (ecz_vanHoveTag m n x))
  map_rel_iff' := by intro a b; rfl


end VanHove
end BoxNesting
end FK
end StatMech
