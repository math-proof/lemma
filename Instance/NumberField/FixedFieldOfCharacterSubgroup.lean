module
public import Def.v1.Atlas.NumberTheoryI.code.AnalyticClassNumber.Part3
@[expose] public section


namespace Section19

instance instNumberFieldFixedField (m : ℕ) [NeZero m]
    (H : Subgroup (DirichletCharacter ℂ m)) :
    NumberField (fixedFieldOfCharacterSubgroup m H) :=
  NumberField.of_intermediateField _

end Section19
