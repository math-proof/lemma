module
public import Def.StatisticalMechanics.Code.FK.TriHexPairOrbitCharts.Part7
@[expose] public section


namespace StatMech.FK.PeriodicPlanar

open Lattice in
abbrev HexagonalPairShape :=
  ({d : Site 2 // siteLexPositive d} × Bool × Bool) ⊕
    {bc : Bool × Bool // boolOrdered bc.1 bc.2}

end StatMech.FK.PeriodicPlanar
