module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Lattice.JordanEnclosureDuality.Part4
public import Theorem.StatisticalMechanics.Code.Lattice.JordanBridgeCycle.Part10
public import Theorem.StatisticalMechanics.Code.Lattice.NoDiagTouchClose.Part4
public import Theorem.StatisticalMechanics.Code.Lattice.JordanClusterBridge.Part5
public import Instance.DecidableRel.AdjJcb_Lcyc
open SimpleGraph Set


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Lattice/JordanClusterBridge.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Lattice

theorem jcb_Lemb_isSub :
    ∀ ⦃i j : Fin 8⦄, jcb_Lcyc.Adj i j → (hypercubicLattice 2).Adj (jcb_Lemb i) (jcb_Lemb j) := by
  intro i j h
  rw [jcb_Lcyc_adj] at h
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  revert h; fin_cases i <;> fin_cases j <;> simp [jcb_LcycRel, jcb_Lemb]


end Lattice
end StatMech
