module
public import Theorem.Analysis.Section_5_6.Part2
public import Theorem.Analysis.Section_5_epilogue.Part2
public import Abbrev.Real.SetRat
public import Abbrev.Real.SimeqRealDedekindCut
@[expose] public section


namespace Chapter5

/-- The isomorphism between the {name}`Chapter5.Real` numbers and the Mathlib reals. -/
noncomputable abbrev Real.equivR : Real ≃ ℝ := Real.equivCut.trans _root_.Real.equivCut.symm

end Chapter5
