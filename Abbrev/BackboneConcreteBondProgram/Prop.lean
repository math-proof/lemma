module
public import Def.StatisticalMechanics.Code.Sharpness.BackboneConcreteBondProgram.Part4
@[expose] public section


namespace StatMech.Sharpness.BackboneConcreteBondProgram

abbrev IntendedOneStepRealization {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] : Prop :=
  SelectorRealization (program (V := V))
    (shb_oneStepPartialSelector (V := V))

end StatMech.Sharpness.BackboneConcreteBondProgram
