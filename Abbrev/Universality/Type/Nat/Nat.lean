module
public import Def.StatisticalMechanics.Code.Universality.HexAllWidthStripGeometry.Part11
@[expose] public section


namespace StatMech.Universality

abbrev HexAWInteriorIncidence (T L : ℕ) :=
  {e : HexAWIncidence T L // hexAWIsInterior e}

end StatMech.Universality
