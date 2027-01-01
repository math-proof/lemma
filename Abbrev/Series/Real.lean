module
public import Abbrev.Series.Prop.Real
@[expose] public section


namespace Chapter7

open Classical in
noncomputable abbrev Series.sum (s : Series) : ℝ := if h : ∃ L, s.convergesTo L then h.choose else 0

end Chapter7
