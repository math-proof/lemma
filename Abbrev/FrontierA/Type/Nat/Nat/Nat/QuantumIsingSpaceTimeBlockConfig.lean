module
public import Abbrev.StatisticalMechanics.Code.FrontierA.QuantumIsingBoundaryComparison
@[expose] public section


namespace StatMech.FrontierA

abbrev QuantumIsingSpaceTimeBlockConfig (n k L : Nat) :=
  Fin n -> QuantumIsingBlockConfig k L

end StatMech.FrontierA
