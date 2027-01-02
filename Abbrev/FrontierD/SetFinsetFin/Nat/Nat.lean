module
public import Mathlib.Order.Hom.PowersetCard
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexSector (N n : ℕ) := Set.powersetCard (Fin N) n

end StatMech.FrontierD
