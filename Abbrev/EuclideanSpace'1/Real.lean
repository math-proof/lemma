module
public import Theorem.Analysis.MeasureTheory.Notation
public import Abbrev.Real.SimeqRealEuclideanSpace'1
@[expose] public section


abbrev EuclideanSpace'.toReal (x: EuclideanSpace' 1) : ℝ := EuclideanSpace'.equiv_Real x
