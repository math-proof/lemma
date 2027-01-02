module
public import Structure.Analysis.Section_5_epilogue
@[expose] public section


namespace Chapter5

abbrev DedekindCut.toSet_R (c: DedekindCut) : Set ℝ := (fun (q:ℚ) ↦ (q:ℝ)) '' c.E

end Chapter5
