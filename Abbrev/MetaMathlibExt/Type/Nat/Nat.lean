module
public import Mathlib.RingTheory.PowerSeries.Basic
public import Def.Combinatorics.Enumerative.Stirling
@[expose] public section


namespace MetaMathlibExt

abbrev pgfFirstData (n m : ℕ) : Type :=
  Σ i : Fin n, (Fin i.val → Fin m) × (Fin (n - 1 - i.val) → Fin (m + 1))

abbrev ZagCyclePairs (n k : ℕ) :=
  {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
    cycleQuotientCount p.1 = 1 ∧
      cycleQuotientCount p.2 = 1 ∧
      cycleQuotientCount (p.1 * p.2) = k}

end MetaMathlibExt
