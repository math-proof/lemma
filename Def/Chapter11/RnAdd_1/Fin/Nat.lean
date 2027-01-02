module
public import Abbrev.v1.Atlas.HighDimensionalStatistics.code.Chapter11.AdvancedResults
@[expose] public section


namespace Chapter11

/-- The `i`-th spatial direction in `ℝⁿ⁺¹` (the first `n` coordinates). -/
noncomputable def spatialDir (n : ℕ) (i : Fin n) : Rn (n + 1) :=
  EuclideanSpace.single (Fin.castSucc i) 1

end Chapter11
