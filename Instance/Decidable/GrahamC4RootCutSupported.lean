module
public import Def.StatisticalMechanics.Code.FrontierA.GrahamCutLatticeCounterexample.Part3
@[expose] public section


namespace StatMech.FrontierA

instance grahamC4RootCutSupported_decidable (S : Finset (Fin 4)) :
    Decidable (GrahamC4RootCutSupported S) := by
  unfold GrahamC4RootCutSupported
  infer_instance

end StatMech.FrontierA
