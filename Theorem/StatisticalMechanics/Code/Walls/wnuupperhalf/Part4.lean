module
import all Def.StatisticalMechanics.Code.Walls.wndwinding.Part2
import all Def.StatisticalMechanics.Code.Walls.wnuupperhalf.Part2
import all Def.StatisticalMechanics.Code.Walls.wnuupperhalf.Part3
import all Def.StatisticalMechanics.Code.Walls.wnuupperhalf.Part4
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Lattice.HypercubicLattice.Part5
public import Theorem.StatisticalMechanics.Code.Lattice.JordanExteriorClosure.Part8
public import Theorem.StatisticalMechanics.Code.Lattice.GaussBonnet.Part4
public import Theorem.StatisticalMechanics.Code.Lattice.CrossingParity.Part2
public import Theorem.StatisticalMechanics.Code.Lattice.WindingWitness.Part4
public import Theorem.StatisticalMechanics.Code.Walls.umffullrev.Part2
public import Theorem.StatisticalMechanics.Code.Walls.wndwinding.Part3
public import Def.StatisticalMechanics.Code.Walls.wnuupperhalf.Part4
open Finset Set SimpleGraph
open scoped BigOperators


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/wnuupperhalf.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Lattice

theorem wnu_doubleSquare_signedList :
    wnu_signedList (![1, 1] : Site 2) wnu_doubleSquare = [1, 1] := by
  have h := wnu_unitSquare_signedList
  unfold wnu_doubleSquare
  unfold wnu_signedList at h ⊢
  rw [SimpleGraph.Walk.darts_append, List.map_append, List.filter_append, h]
  rfl


theorem wnu_doubleSquare_not_alternates :
    ¬ wnu_Alternates (![1, 1] : Site 2) wnu_doubleSquare := by
  unfold wnu_Alternates
  rw [wnu_doubleSquare_signedList]
  exact wnu_not_alt_oneOne


theorem wnu_doubleSquare_signedCross_two :
    wnd_signedCross (![1, 1] : Site 2) wnu_doubleSquare = 2 := by
  unfold wnu_doubleSquare
  rw [wnd_signedCross_append, wnd_unitSquareLoop_signedCross]; norm_num


theorem wnu_doubleSquare_not_pm_one :
    ¬ (wnd_signedCross (![1, 1] : Site 2) wnu_doubleSquare = 1 ∨
       wnd_signedCross (![1, 1] : Site 2) wnu_doubleSquare = -1) := by
  rw [wnu_doubleSquare_signedCross_two]; decide


end Lattice
end StatMech
