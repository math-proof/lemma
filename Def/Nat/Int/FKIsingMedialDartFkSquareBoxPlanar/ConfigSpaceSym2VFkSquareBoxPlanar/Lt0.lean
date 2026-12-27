module
public import Theorem.StatisticalMechanics.Code.Universality.IsingFermionicSquareWiredPortGeometry.Part32
@[expose] public section
open StatMech StatMech.FK StatMech.Lattice StatMech.FrontierD
open StatMech.Universality


noncomputable def Nat.fkIsingSquareWiredMacroGauge
    (n : Nat) (hn : 0 < n)
    (omega : ConfigSpace (Sym2 (fkSquareBoxPlanar n).V))
    (d : FKIsingMedialDart (fkSquareBoxPlanar n)) : Int :=
  let code := fkIsingSquareWiredPortMacroCodeWord n hn omega d
  let raw := fkIsingSquareSignedEighthTurn
    (fkIsingSquareWiredDirectedTangentCode n hn
      (fkIsingSquareWiredBlackOfDart n d).1)
    (code.head (fkIsingSquareWiredPortMacroCodeWord_ne_nil n hn omega d))
  if 0 < raw then raw + 8 else raw
