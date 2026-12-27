module
import all Def.StatisticalMechanics.Code.Universality.HexBridgeFull
import all Def.StatisticalMechanics.Code.Universality.HexBridgeFull.Part2
import all Def.StatisticalMechanics.Code.Universality.HexLattice.Part6
import all Def.StatisticalMechanics.Code.Universality.HexLattice.Part7
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Universality.HexLattice.Part11
public import Def.StatisticalMechanics.Code.Universality.HexBridgeDecomp.Part9
public import Def.StatisticalMechanics.Code.Universality.HexBridgeFull.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexBridgeFull.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open List

open HexWalk


@[simp]
theorem hxb_walkOf_turns (a : ℂ) (h0 : ℤ) (γ : List (ℕ × ℤ)) :
    (hxb_walkOf a h0 γ).turns = hxb_rungTurns γ := by unfold hxb_walkOf; rfl

@[simp]
theorem hxb_walkOf_startMid (a : ℂ) (h0 : ℤ) (γ : List (ℕ × ℤ)) :
    (hxb_walkOf a h0 γ).startMid = a := by unfold hxb_walkOf; rfl

@[simp]
theorem hxb_walkOf_h0 (a : ℂ) (h0 : ℤ) (γ : List (ℕ × ℤ)) :
    (hxb_walkOf a h0 γ).h0 = h0 := by unfold hxb_walkOf; rfl


@[simp]
theorem hxb_walkOf_numVertices (a : ℂ) (h0 : ℤ) (γ : List (ℕ × ℤ)) :
    (hxb_walkOf a h0 γ).numVertices = γ.length + 1 := by
  simp [hxb_walkOf, hxb_rungTurns, numVertices]


theorem hxb_walkOf_turning (a : ℂ) (h0 : ℤ) (γ : List (ℕ × ℤ)) :
    (hxb_walkOf a h0 γ).turning = (Real.pi / 3) * ((hxb_rungTurns γ).sum : ℝ) := by
  simp [hxb_walkOf, hxb_rungTurns, turning, turnCount]


end StatMech.Universality
