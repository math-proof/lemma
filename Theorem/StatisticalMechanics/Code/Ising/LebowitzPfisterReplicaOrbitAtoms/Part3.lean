module
import all Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaOrbitAtoms.Part3
public import Theorem.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaOrbitWeight.Part2
public import Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaOrbitAtoms.Part3
open Finset
open scoped symmDiff


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Ising/LebowitzPfisterReplicaOrbitAtoms.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Ising

open StatMech.Sharpness

open StatMech.Sharpness.FluxEdgeCopy

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

theorem lpReplicaAggregateProfileOrbitInequality_of_atomCard
    (G : SimpleGraph V) (sites : I -> V)
    (beta : Real) (J : Sym2 V -> Real) (hf : V -> Real) (r : Real)
    (hbeta : 0 <= beta) (hJ : ∀ e, 0 <= J e)
    (hhf : ∀ x, 0 <= hf x) (hr : 0 <= r)
    (hcard : ∀ q i j, i ≠ j ->
      LPReplicaOffdiagOrbitAtomCardInequality G sites i j q) :
    LPReplicaAggregateProfileOrbitInequality G sites beta J hf r := by
  apply lpReplicaAggregateProfileOrbitInequality_of_offdiag
    G sites beta J hf r hbeta hJ hhf hr
  intro q i j hij
  let Si := lpMatchingSeamSource
    (lpReplicaCurrentLeft sites) (lpReplicaCurrentRight sites) i
  let Sj := lpMatchingSeamSource
    (lpReplicaCurrentLeft sites) (lpReplicaCurrentRight sites) j
  let T := lpMatchingGhostSource
    (lpReplicaCurrentGhost0 : LPReplicaCurrentVertex V)
    lpReplicaCurrentGhost1
  exact lpReplicaProfileOrbitMass_le_add_of_card_atoms
    G sites beta J hf r hbeta hJ hhf hr
      ∅ (Si ∆ Sj ∆ T) Si (Sj ∆ T) Sj (Si ∆ T) q
      (hcard q i j hij)

end
end StatMech.Ising
