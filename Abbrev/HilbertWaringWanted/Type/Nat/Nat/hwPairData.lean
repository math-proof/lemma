module
public import Abbrev.NumberTheory.HilbertWaring
@[expose] public section


namespace MathlibExt.NumberTheory.HilbertWaringWanted

abbrev hwPairData (H M : ℕ) :=
  (hwSigned H × hwSigned H) × (Fin (2 * M + 1) × Fin (2 * M + 1))

end MathlibExt.NumberTheory.HilbertWaringWanted
