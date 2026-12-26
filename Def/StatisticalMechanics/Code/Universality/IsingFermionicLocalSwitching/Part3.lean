module
public import Theorem.StatisticalMechanics.Code.Universality.IsingFermionicDobrushin.Part8
public import Theorem.StatisticalMechanics.Code.FK.FinitePatternEnergy.Part3
public import Theorem.StatisticalMechanics.Code.Universality.IsingFermionicLocalSwitching.Part3
open Finset Complex
open scoped BigOperators


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/IsingFermionicLocalSwitching.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open StatMech StatMech.FK StatMech.Lattice StatMech.BeffaraDC

noncomputable section

namespace FKIsingDobrushinDomain

variable {P : PlanarZ2Subgraph} {M : Type*} [Fintype M] [DecidableEq M]

variable (D : FKIsingDobrushinDomain P M)

def ClosedOpenPairedBalance (crossingEdge : Sym2 P.V)
    (edges : Fin 4 -> M) : Prop :=
  forall omega,
    (D.fermionicSummand (setClosed crossingEdge omega) (edges 0) +
        D.fermionicSummand (setOpen crossingEdge omega) (edges 0)) -
      (D.fermionicSummand (setClosed crossingEdge omega) (edges 1) +
        D.fermionicSummand (setOpen crossingEdge omega) (edges 1)) =
    Complex.I *
      ((D.fermionicSummand (setClosed crossingEdge omega) (edges 2) +
          D.fermionicSummand (setOpen crossingEdge omega) (edges 2)) -
        (D.fermionicSummand (setClosed crossingEdge omega) (edges 3) +
          D.fermionicSummand (setOpen crossingEdge omega) (edges 3)))


end FKIsingDobrushinDomain
end
end StatMech.Universality
