module
public import Structure.StatisticalMechanics.Code.Exact3D.Intervals
@[expose] public section


namespace StatMech.Exact3D.RatInterval

abbrev IntervalVector (n : ℕ) : Type :=
  Fin n → RatInterval

end StatMech.Exact3D.RatInterval
