module
public import Def.StatisticalMechanics.Code.FrontierA.IsoradialKacWardLaplacian.Part3
@[expose] public section


namespace StatMech.FrontierA

abbrev finiteCRSFWitnessFiber {V : Type*} [Fintype V] [DecidableEq V] (next : V → V) :=
  {X : finiteCRSFWitness V // finiteCRSFWitnessNext X = next}

end StatMech.FrontierA
