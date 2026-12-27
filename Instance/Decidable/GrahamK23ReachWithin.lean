module
public import Def.StatisticalMechanics.Code.FrontierA.GrahamCutLatticeCounterexample.Part5
@[expose] public section


namespace StatMech.FrontierA

instance grahamK23ReachWithin_decidable
    (C : Finset (Fin 5)) (u v : Fin 5) :
    Decidable (grahamK23ReachWithin C u v) := by
  unfold grahamK23ReachWithin
  infer_instance

end StatMech.FrontierA
