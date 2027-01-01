module
public import Mathlib
public import Mathlib.Algebra.Field.Power
public import Theorem.Analysis.Section_7_2.Part3
public import Abbrev.Series.Real
public import Abbrev.Series.Series
@[expose] public section


namespace Chapter7

abbrev Series.converges (s : Series) : Prop := ∃ L, s.convergesTo L

end Chapter7


namespace Chapter7

abbrev Series.absConverges (s:Series) : Prop := s.abs.converges

abbrev Series.condConverges (s:Series) : Prop := s.converges ∧ ¬ s.absConverges

abbrev Series.diverges (s : Series) : Prop := ¬s.converges

end Chapter7
