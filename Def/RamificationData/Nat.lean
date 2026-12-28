module
public import Structure.v1.Atlas.NumberTheoryI.code.ArtinUnramified
@[expose] public section


def ArtinUnramified.RamificationData.e (rd : ArtinUnramified.RamificationData) : ℕ :=
  rd.e₀ * rd.e_inf
