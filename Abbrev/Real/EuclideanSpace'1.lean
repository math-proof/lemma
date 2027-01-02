module
public import Theorem.Analysis.MeasureTheory.Notation
public import Abbrev.Real.SimeqRealEuclideanSpace'1
@[expose] public section


abbrev Real.toEuclideanSpace' (x: ℝ) : EuclideanSpace' 1 := Real.equiv_EuclideanSpace' x
