module
public import Def.StatisticalMechanics.Code.FK.TriHexFKFiniteWiredSweep.Part3
@[expose] public section


namespace StatMech.FK.PeriodicPlanar

open StatMech.Lattice in
abbrev TriHexPlanarFiniteTerminal (n : Nat) :=
  {v : Site 2 // v ∈ triHexPlanarFiniteTerminalFinset n}

end StatMech.FK.PeriodicPlanar
