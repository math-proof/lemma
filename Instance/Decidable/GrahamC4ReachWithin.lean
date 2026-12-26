module
public import Def.StatisticalMechanics.Code.FrontierA.GrahamCutLatticeCounterexample.Part2
@[expose] public section


namespace StatMech.FrontierA

instance grahamC4ReachWithin_decidable
    (C : Finset (Fin 4)) (u v : Fin 4) :
    Decidable (grahamC4ReachWithin C u v) := by
  unfold grahamC4ReachWithin
  infer_instance

end StatMech.FrontierA
