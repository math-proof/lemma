module
public import Mathlib
@[expose] public section


namespace BrouwerFixedPoint

/-- Local abbreviation for the closed unit disk `D^n ⊆ ℝ^n` in the Brouwer fixed-point
section. -/
abbrev Disk (n : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Local abbreviation for the unit sphere `S^{n-1} ⊆ ℝ^n` in the Brouwer fixed-point
section. -/
abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

end BrouwerFixedPoint
