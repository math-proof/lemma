module
public import Abbrev.StatisticalMechanics.Code.FrontierA.IsingTorusGaussianDomination
@[expose] public section


namespace StatMech.FrontierA

abbrev IsingTorusDirectedEdge (d k : Nat) :=
  IsingDyadicTorus d k × Fin d

end StatMech.FrontierA
