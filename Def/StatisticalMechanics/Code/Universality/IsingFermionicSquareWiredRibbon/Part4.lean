module
public import Def.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredCompletion.Part19
public import Theorem.StatisticalMechanics.Code.FrontierA.PermCycleQuotientCount.Part2
public import Theorem.StatisticalMechanics.Code.FrontierA.FKTutte
public import Abbrev.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredRibbon
open Equiv SimpleGraph


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/IsingFermionicSquareWiredRibbon.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open StatMech StatMech.FK StatMech.Lattice StatMech.FrontierD

noncomputable section

def fkIsingSquareWiredBlackBoundaryPerm
    (n : Nat) (hn : 0 < n)
    (omega : ConfigSpace (Sym2 (fkSquareBoxPlanar n).V)) :
    Equiv.Perm (FKIsingSquareWiredBlackCarrier n) :=
  (fkIsingSquareWiredBoundaryStep n hn omega).subtypePerm fun x => by
    rw [fkIsingSquareWiredCarrierColor_boundaryStep]

end
end StatMech.Universality
