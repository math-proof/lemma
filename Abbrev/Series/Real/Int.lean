module
public import Structure.Analysis.Section_7_2
@[expose] public section


namespace Chapter7

/-- Definition 7.2.2 (Convergence of series) -/
noncomputable abbrev Series.«partial» (s : Series) (N:ℤ) : ℝ := ∑ n ∈ Finset.Icc s.m N, s.seq n

end Chapter7
