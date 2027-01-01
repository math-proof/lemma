module
public import Abbrev.Analysis.Section_7_2.Part2
@[expose] public section


namespace Chapter7

abbrev Series.convergesTo (s : Series) (L:ℝ) : Prop := Filter.atTop.Tendsto (s.«partial») (nhds L)

end Chapter7
