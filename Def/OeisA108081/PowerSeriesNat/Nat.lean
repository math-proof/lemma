module
public import Def.OeisA108081.PowerSeriesNat
@[expose] public section


namespace OeisA108081

open Nat in
noncomputable def fibTreePartialSeries (m : ℕ) : PowerSeries ℕ :=
  ∑ r ∈ Finset.range (m + 1),
    PowerSeries.C (fib (r + 1)) * catalanTreeSeries ^ r

end OeisA108081
