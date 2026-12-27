module
public import Def.StatisticalMechanics.Code.Universality.IsingFermionicMedialComplex.Part7
public import Theorem.StatisticalMechanics.Code.FrontierD.FKQgt4SquareFiniteDuality
public import Theorem.StatisticalMechanics.Code.Lattice.EarContraction.Part9
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Theorem.StatisticalMechanics.Code.Universality.IsingFermionicSquareBox.Part12
@[expose] public section


namespace StatMech.Universality

open Finset SimpleGraph in
open StatMech StatMech.FK StatMech.Lattice StatMech.FrontierD in
set_option backward.isDefEq.respectTransparency false in
public inductive FKIsingSquareEdgeEndpoint
  | tail | head
deriving DecidableEq, Fintype

end StatMech.Universality
