module
public import Theorem.Analysis.MeasureTheory.Notation
public import Abbrev.Real.SimeqRealEuclideanSpace'1
@[expose] public section


/-- The 2D wedge product (signed area parallelogram factor) of two vectors. -/
abbrev EuclideanSpace'.plane_wedge (x y: EuclideanSpace' 2) := x 1 * y 0 - x 0 * y 1
