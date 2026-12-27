module
public import Def.StatisticalMechanics.Code.FrontierA.GrahamCutLatticeCounterexample.Part6
@[expose] public section


namespace StatMech.FrontierA

instance grahamK23RootCutSupported_decidable (S : Finset (Fin 5)) :
    Decidable (GrahamK23RootCutSupported S) := by
  unfold GrahamK23RootCutSupported
  infer_instance

end StatMech.FrontierA
