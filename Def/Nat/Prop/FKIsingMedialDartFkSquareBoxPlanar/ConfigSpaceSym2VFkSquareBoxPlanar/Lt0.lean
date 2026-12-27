module
public import Def.Nat.Int.FKIsingMedialDartFkSquareBoxPlanar.ConfigSpaceSym2VFkSquareBoxPlanar.Lt0
@[expose] public section
open StatMech StatMech.FK StatMech.Lattice StatMech.FrontierD
open StatMech.Universality


noncomputable def Nat.fkIsingSquareWiredMacroTurnCoboundaryAt
    (n : Nat) (hn : 0 < n)
    (omega : ConfigSpace (Sym2 (fkSquareBoxPlanar n).V))
    (d : FKIsingMedialDart (fkSquareBoxPlanar n)) : Prop :=
  let code := fkIsingSquareWiredPortMacroCodeWord n hn omega
  let f := fkIsingSquareWiredPortNext n hn omega
  carrierAdjacentSum fkIsingSquareSignedEighthTurn (code d) +
      fkIsingSquareSignedEighthTurn
        ((code d).getLast
          (fkIsingSquareWiredPortMacroCodeWord_ne_nil n hn omega d))
        ((code (f d)).head
          (fkIsingSquareWiredPortMacroCodeWord_ne_nil n hn omega (f d))) ≡
    fkIsingSquareWiredTransitionTurn n hn omega
        (fkIsingSquareWiredBlackOfDart n d).1
        (fkIsingSquareWiredTransitionMate n hn omega
          (fkIsingSquareWiredBlackOfDart n d).1) +
      Nat.fkIsingSquareWiredMacroGauge n hn omega (f d) -
      Nat.fkIsingSquareWiredMacroGauge n hn omega d [ZMOD 16]
