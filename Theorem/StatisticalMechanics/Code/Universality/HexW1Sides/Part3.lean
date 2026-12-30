module
import all Def.StatisticalMechanics.Code.Universality.HexLattice.Part11
import all Def.StatisticalMechanics.Code.Universality.HexLattice.Part9
import all Def.StatisticalMechanics.Code.Universality.HexW1Sides
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Universality.HexInfraWinding
public import Theorem.StatisticalMechanics.Code.Universality.HexInfraHeading
public import Theorem.StatisticalMechanics.Code.Universality.HexConnClosed
public import Def.StatisticalMechanics.Code.Universality.HexW1Sides


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexW1Sides.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open HexWalk List Complex Filter Topology

open scoped BigOperators Real Topology


theorem hexW1_trivialSide_turning_zero (a : ℂ) (h0 : ℤ) :
    (HexWalk.ofTurns a h0 ([] : List ℤ)).turning = 0 := by
  have hadm : (HexWalk.ofTurns a h0 ([] : List ℤ)).IsLegalSAW
      ∧ (HexWalk.ofTurns a h0 ([] : List ℤ)).StaysIn (fun m => m = a)
      ∧ (HexWalk.ofTurns a h0 ([] : List ℤ)).EndsAt a := by
    refine ⟨trivialWalk_isLegalSAW a h0, ?_, trivialWalk_endMid a h0⟩
    intro m hm
    have hmids : (HexWalk.ofTurns a h0 ([] : List ℤ)).mids = [a] := by
      unfold HexWalk.mids HexWalk.ofTurns; simp only [HexWalk.midsAux_nil]
    rw [hmids] at hm
    rw [List.mem_singleton] at hm; exact hm
  have hkey := (hexW1_trivialSide a h0).turning_const ([] : List ℤ) hadm
  have hH : (hexW1_trivialSide a h0).H = h0 := rfl
  rw [hH] at hkey
  rw [hkey]; ring

end StatMech.Universality
