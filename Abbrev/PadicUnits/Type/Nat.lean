module
public import Mathlib.NumberTheory.Padics.RingHoms
@[expose] public section


namespace PadicUnits

/-- The group of units of $\mathbb{Z}_p$, abbreviated `padicUnits p`. -/
abbrev padicUnits (p : ℕ) [Fact (Nat.Prime p)] : Type := (ℤ_[p])ˣ

end PadicUnits
