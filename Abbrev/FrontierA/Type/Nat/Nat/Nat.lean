module
public import Abbrev.StatisticalMechanics.Code.FrontierA.QuantumIsingThermodynamicLimit
public import Structure.StatisticalMechanics.Code.FrontierA.Z2GaugeCubicalDualGeometry
@[expose] public section


namespace StatMech.FrontierA

abbrev QuantumIsingSpaceTimeTwoBlockConfig (n A B : Nat) :=
  Fin n -> QuantumIsingTwoBlockConfig A B

abbrev CubicalDualVertex (a b c : Nat) := Option (CubicalCell a b c)

end StatMech.FrontierA
