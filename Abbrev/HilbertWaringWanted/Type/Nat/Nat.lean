module
public import Def.NumberTheory.HilbertWaring.Part9
@[expose] public section


namespace MathlibExt.NumberTheory.HilbertWaringWanted

abbrev hwBlockChoice (r N : ℕ) : Type :=
  Σ h : hwSigned N,
    (Fin r → Fin (hwBlockLength N h + 1)) ×
      (Fin r → Fin (hwBlockLength N h + 1))

end MathlibExt.NumberTheory.HilbertWaringWanted
