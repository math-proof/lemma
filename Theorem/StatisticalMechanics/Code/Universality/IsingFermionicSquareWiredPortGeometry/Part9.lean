module
public import Theorem.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredOneVisitInsertedPhase
public import Theorem.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredTangentCode
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardAdaptiveClosure
public import Theorem.StatisticalMechanics.Code.FrontierA.KacWardRectilinearPolygonBridge.Part2
public import Def.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredPortGeometry.Part9
public import Theorem.StatisticalMechanics.Code.Universality.IsingFermionicSquareBox.Part21


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/IsingFermionicSquareWiredPortGeometry.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open StatMech StatMech.FK StatMech.Lattice StatMech.FrontierD

open scoped Affine

noncomputable section

@[simp] theorem fkIsingSquareWiredDartSlot_dartOfSlot
    (n : Nat) (x : (fkSquareBoxPlanar n).V × Fin 8)
    (h : fkIsingSquareWiredSlotAvailable n x) :
    fkIsingSquareWiredDartSlot n
        (fkIsingSquareWiredDartOfSlot n x h) = x := by
  rcases x with ⟨u, i⟩
  let hd : fkIsingSquareDirectionAvailable n u
      (fkIsingSquareWiredPortSlotDirection i) := h
  simp only [fkIsingSquareWiredDartOfSlot, fkIsingSquareWiredDartSlot]
  apply Prod.ext
  · exact fkIsingSquareDirectionDart_endpoint n u
      (fkIsingSquareWiredPortSlotDirection i) hd
      (fkIsingSquareWiredPortSlotTurn i)
  · change fkIsingSquareWiredPortSlot
        (fkIsingSquareDartDirection n
          (fkIsingSquareDirectionDart n u
            (fkIsingSquareWiredPortSlotDirection i) hd
            (fkIsingSquareWiredPortSlotTurn i)))
        (fkIsingSquareSideCorner
          (fkIsingSquareDirectionDart n u
            (fkIsingSquareWiredPortSlotDirection i) hd
            (fkIsingSquareWiredPortSlotTurn i)).2).2 = i
    rw [fkIsingSquareDirectionDart_direction, fkIsingSquareDirectionDart_turn]
    exact fkIsingSquareWiredPortSlot_direction_turn i

@[simp] theorem fkIsingSquareWiredDartOfSlot_dartSlot
    (n : Nat) (d : FKIsingMedialDart (fkSquareBoxPlanar n)) :
    fkIsingSquareWiredDartOfSlot n (fkIsingSquareWiredDartSlot n d)
        (by simpa [fkIsingSquareWiredSlotAvailable,
          fkIsingSquareWiredDartSlot] using
            fkIsingSquareDartDirection_available n d) = d := by
  simpa [fkIsingSquareWiredDartOfSlot,
    fkIsingSquareWiredDartSlot] using
      fkIsingSquareDirectionDart_reconstruct n d

theorem fkIsingSquareWiredSlotIntPosition_dartSlot
    (n : Nat) (d : FKIsingMedialDart (fkSquareBoxPlanar n)) :
    fkIsingSquareWiredSlotIntPosition n
        (fkIsingSquareWiredDartSlot n d) =
      fkIsingSquareWiredPortIntPosition n d := by
  rw [← fkIsingSquareDirectionDart_reconstruct n d]
  simp [fkIsingSquareWiredDartSlot, fkIsingSquareWiredSlotIntPosition,
    fkIsingSquareWiredPortIntPosition_directionDart]

theorem fkIsingSquareWiredDartSlot_injective (n : Nat) :
    Function.Injective (fkIsingSquareWiredDartSlot n) := by
  intro d f h
  apply fkIsingSquareWiredPortIntPosition_injective n
  rw [← fkIsingSquareWiredSlotIntPosition_dartSlot n d,
    ← fkIsingSquareWiredSlotIntPosition_dartSlot n f, h]


theorem fkIsingSquareWiredSlotRingMidpoint_injective (n : Nat) :
    Function.Injective
      (fun x : (fkSquareBoxPlanar n).V × Fin 8 =>
        fkIsingSquareWiredSlotIntPosition n x +
          fkIsingSquareWiredSlotIntPosition n (x.1, x.2 + 1)) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;>
    simp [fkIsingSquareWiredSlotIntPosition,
      fkIsingSquareWiredPortOctagonOffset] at hx hy
  all_goals try omega
  all_goals
    have h0 : u.1 0 = v.1 0 := by omega
    have h1 : u.1 1 = v.1 1 := by omega
    have huv : u = v := by
      apply Subtype.ext
      funext k
      fin_cases k
      · exact h0
      · exact h1
    subst v
    rfl


end
end StatMech.Universality
