module
public import Def.StatisticalMechanics.Code.FrontierD.FKRectBoundaryConnectivityTransfer.Part4
@[expose] public section


namespace StatMech.FrontierD

abbrev FKRectLayerVertex (W : Nat) := Fin 3 × Fin W

abbrev FKRectBoundaryConnectivityState (W : Nat) :=
  {state : FKRectBoundaryState W // state.IsConnectivity}

end StatMech.FrontierD
