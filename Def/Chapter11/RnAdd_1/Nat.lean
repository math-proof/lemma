module
public import Abbrev.v1.Atlas.HighDimensionalStatistics.code.Chapter11.AdvancedResults
@[expose] public section


namespace Chapter11

/-- The unit vector pointing in the time direction (the last coordinate) of
`ℝⁿ⁺¹`. -/
noncomputable def timeDir (n : ℕ) : Rn (n + 1) := EuclideanSpace.single (Fin.last n) 1

end Chapter11
