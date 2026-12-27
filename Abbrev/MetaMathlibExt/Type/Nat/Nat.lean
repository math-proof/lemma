module
public import Mathlib.RingTheory.PowerSeries.Basic
@[expose] public section


namespace MetaMathlibExt

abbrev pgfFirstData (n m : ℕ) : Type :=
  Σ i : Fin n, (Fin i.val → Fin m) × (Fin (n - 1 - i.val) → Fin (m + 1))

end MetaMathlibExt
