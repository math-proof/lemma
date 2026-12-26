module
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardRectilinearDeletion.Part2
public import Theorem.StatisticalMechanics.Code.Onsager.DecorationFormalMultiaffine
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardRectilinearFormal
open scoped BigOperators
open Finset SimpleGraph


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/KacWardRectilinearFormal.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

open StatMech.Onsager


noncomputable def kwGraphFormalLogCoeff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (phase : G.Dart → G.Dart → ℂ) (m : Sym2 V →₀ ℕ) : ℂ :=
  -(∑ r ∈ Finset.range (ons_finsuppTotalDegree m),
      (∑ loop : Fin (r + 1) → G.Dart,
        if kwGraphLoopExponent G loop = m then
          kwGraphLoopScalar G phase loop
        else 0) / ((r : ℂ) + 1)) / 2

noncomputable def kwGraphFormalLog
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (phase : G.Dart → G.Dart → ℂ) : MvPowerSeries (Sym2 V) ℂ :=
  kwGraphFormalLogCoeff G phase

end StatMech.FrontierA
