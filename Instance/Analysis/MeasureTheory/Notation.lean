module

public import Mathlib
public import Theorem.Analysis.MeasureTheory.Notation
public import Abbrev.Real.SimeqRealEuclideanSpace'1

@[expose] public section

instance EuclideanSpace'.inst_coeReal : Coe ℝ (EuclideanSpace' 1) := ⟨Real.equiv_EuclideanSpace'⟩

