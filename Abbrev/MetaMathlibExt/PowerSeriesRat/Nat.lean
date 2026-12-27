module
public import Def.Combinatorics.Enumerative.BinomialTMotzkinPaths
@[expose] public section


namespace MetaMathlibExt

noncomputable abbrev binomialTMotzkinPS (t : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ((((binomialTMotzkinCount t n 0 : ℕ))) : ℚ))

end MetaMathlibExt
