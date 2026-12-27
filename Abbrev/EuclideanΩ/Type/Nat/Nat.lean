module
public import Abbrev.v1.Atlas.GeometryOfManifolds.code.EuclideanDFS
@[expose] public section


namespace EuclideanΩ

/-- Continuous-fibre version of `EuclideanΩ`: pointwise *continuous* alternating multilinear maps.
This is the regularity needed for the differential to be defined via `fderiv`. -/
abbrev CEuclideanΩ (n : ℕ) (p : ℕ) := Eℝ n → (Eℝ n [⋀^Fin p]→L[ℝ] ℝ)

end EuclideanΩ
