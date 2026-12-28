module
public import Def.RamificationData.Nat
@[expose] public section


def ArtinUnramified.RamificationData.IsTotallyUnramified
    (rd : ArtinUnramified.RamificationData) : Prop :=
  rd.e = 1
