module
public import Def.StatisticalMechanics.Code.FrontierD.FKMedialLoopTopology.Part2
@[expose] public section


namespace StatMech.FrontierD

abbrev FKMedialLoop (T : EvenTorus)
    (pairing : FKMedialLoopPairing T) :=
  (fkMedialLoopGraph T pairing).ConnectedComponent

end StatMech.FrontierD
