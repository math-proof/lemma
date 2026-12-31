module
public import Abbrev.Analysis.Section_7_2
@[expose] public section


namespace Chapter7

abbrev Series.from (s:Series) (m₁:ℤ) : Series := mk' (m := max s.m m₁) (fun n ↦ s.seq (n:ℤ))

end Chapter7
