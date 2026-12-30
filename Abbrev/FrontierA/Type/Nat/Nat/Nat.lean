module
public import Abbrev.StatisticalMechanics.Code.FrontierA.QuantumIsingThermodynamicLimit
@[expose] public section


namespace StatMech.FrontierA

abbrev QuantumIsingSpaceTimeTwoBlockConfig (n A B : Nat) :=
  Fin n -> QuantumIsingTwoBlockConfig A B

end StatMech.FrontierA
