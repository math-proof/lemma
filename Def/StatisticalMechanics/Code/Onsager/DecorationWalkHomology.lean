module
public import Theorem.StatisticalMechanics.Code.Onsager.DecorationWalkTransition
public import Theorem.StatisticalMechanics.Code.Onsager.TorusLoopHomology.Part2


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Onsager/DecorationWalkHomology.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Onsager

open BigOperators

def ons_decCycleDartList {L : ℕ} {d : ons_Dart L}
    (q : (ons_decGraph L).Walk d d) : List (ons_Dart L) :=
  (ons_decCycleFirstReturn q).dropLast

def ons_decCycleDartLoop {L : ℕ} {d : ons_Dart L}
    (q : (ons_decGraph L).Walk d d) :
    Fin (ons_decCycleDartList q).length → ons_Dart L :=
  (ons_decCycleDartList q).get

end StatMech.Onsager
