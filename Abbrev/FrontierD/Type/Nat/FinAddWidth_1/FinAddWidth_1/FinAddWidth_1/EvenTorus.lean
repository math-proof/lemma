module
public import Abbrev.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairFractionalTransport
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexMarkedPairFractionalTransport
    (T : EvenTorus)
    (lower middle upper : Fin (T.width + 1)) (k : Nat) :=
  FiniteFractionalTransport
    (SixVertexMarkedPairSource T lower upper)
    (SixVertexMarkedPairTarget T middle)
    (fun pair => sixVertexMarkedPairMultiplicity pair.1.1 pair.2.1 k)
    (fun pair => sixVertexMarkedPairMultiplicity pair.1.1 pair.2.1 k)

end StatMech.FrontierD
