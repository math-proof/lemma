module
public import Mathlib
public import Theorem.Analysis.Section_5_1.Part9
public import Theorem.Analysis.Section_5_3.Part12
public import Theorem.Analysis.Section_5_epilogue.Part5
public import Theorem.Analysis.Section_6_1.Part11
public import Abbrev.Sequence.Prop.Convergent
@[expose] public section


namespace Chapter6

open Classical in
/--
  Definition 6.1.8.  We give the limit of a sequence the junk value of {lean}`0` if it is not convergent.
-/
noncomputable abbrev «lim» (a:Sequence) : ℝ := if h: a.Convergent then h.choose else 0

end Chapter6
