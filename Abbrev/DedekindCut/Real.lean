module
public import Abbrev.DedekindCut.SetReal
@[expose] public section


namespace Chapter5

noncomputable abbrev DedekindCut.toR (c: DedekindCut) : ℝ := sSup c.toSet_R

end Chapter5
