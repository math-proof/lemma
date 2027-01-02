module
public import Mathlib
public import Theorem.Analysis.Section_5_3.Part12
public import Abbrev.Real.Prop
@[expose] public section


namespace Chapter5

open Classical in
/-- Need to use classical logic here because {name}`IsPos` and {name}`IsNeg` are not decidable -/
noncomputable abbrev Real.abs (x:Real) : Real := if x.IsPos then x else (if x.IsNeg then -x else 0)

end Chapter5
