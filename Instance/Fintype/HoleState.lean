/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/GrahamGateDiscrepancy.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Structure.StatisticalMechanics.Code.FrontierA.GrahamGateDiscrepancy.Part2
noncomputable section

@[expose] public section

namespace StatMech.FrontierA


noncomputable instance instFintypeRelationPartialMatchingHoleState
    {A B : Type*} [Fintype A] [Fintype B] (r : A -> B -> Prop) :
    Fintype (RelationPartialMatching.HoleState r) := by
  classical
  letI : Fintype (RelationPartialMatching r) :=
    instFintypeRelationPartialMatching r
  let encode : RelationPartialMatching.HoleState r ->
      RelationPartialMatching r × A := fun state => (state.matching, state.hole)
  apply Fintype.ofInjective encode
  intro x y h
  cases x
  cases y
  cases h
  rfl

end StatMech.FrontierA
