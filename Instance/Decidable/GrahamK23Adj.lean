module
public import Def.StatisticalMechanics.Code.FrontierA.GrahamCutLatticeCounterexample.Part4
@[expose] public section


namespace StatMech.FrontierA

instance grahamK23Adj_decidable (u v : Fin 5) :
    Decidable (grahamK23Adj u v) := by
  unfold grahamK23Adj
  infer_instance

end StatMech.FrontierA
