module
public import Abbrev.v1.Atlas.HighDimensionalStatistics.code.Chapter11.AdvancedResults
@[expose] public section


namespace Chapter11

/-- The last coordinate of a point of `ℝⁿ⁺¹` (interpreted as the time variable
for the heat equation). -/
def lastCoord (n : ℕ) (x : Rn (n + 1)) : ℝ :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ) x) (Fin.last n)

end Chapter11
